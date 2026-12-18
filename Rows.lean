import Sun644
open Sun644
namespace Rows
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def pre (s z : Nat) := if z%256 ≤ s then s - z%256 else s+256-z%256
def carry (s z : Nat) := if z%256 ≤ s then z/256 else z/256+1
theorem balance {s z : Nat} (hs : s<256) :
    pre s z < 256 ∧ 256*carry s z+s=pre s z+z := by
  unfold pre carry
  split <;> omega

def row {α} (f : α → Int) (b : Nat → Nat) (s : Nat) : List α → Nat
  | [] => 0
  | x::xs => (if f x < 0 then 0 else
        b (pre s (f x).toNat) <<< carry s (f x).toNat) ||| row f b s xs
theorem row_sound {α} (f : α → Int) (b : Nat → Nat) (s : Nat) (hs : s<256)
    (xs : List α) (i : Nat) (h : (row f b s xs).testBit i = true) :
    ∃ (x : α) (u j : Nat), (b u).testBit j=true ∧
      ((256*i+s:Nat):Int) = ((256*j+u:Nat):Int)+f x := by
  induction xs with
  | nil => simp [row] at h
  | cons x xs ih =>
    simp only [row, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hx | hx
    · by_cases hneg : f x < 0
      · simp [hneg] at hx
      · simp only [ite_eq_right hneg, Nat.testBit_shiftLeft, Bool.and_eq_true,
          decide_eq_true_eq] at hx
        refine ⟨x, pre s (f x).toNat, i-carry s (f x).toNat, hx.2, ?_⟩
        have h0 := Int.toNat_of_nonneg (show 0 ≤ f x by omega)
        have h1 := (balance (z := (f x).toNat) hs).2
        omega
    · exact ih hx

structure Slot (P : Nat → Prop) where
  s : Nat
  mask : Nat
  ok : ∀ i, mask.testBit i = true → P (256*i+s)
inductive Bank (P : Nat → Prop) where
  | leaf : Slot P → Bank P
  | node : Nat → Bank P → Bank P → Bank P
def Bank.val {P} : Bank P → Nat → Nat
  | .leaf e, s => if s=e.s then e.mask else 0
  | .node m l r, s => if s<m then l.val s else r.val s
theorem Bank.ok {P} (b : Bank P) (s i : Nat) (h : (b.val s).testBit i = true) :
    P (256*i+s) := by
  induction b with
  | leaf e =>
    by_cases he : s = e.s
    · subst s; exact e.ok i (by simpa [Bank.val] using h)
    · simp [Bank.val,he] at h
  | node m l r hl hr =>
    by_cases he : s<m
    · exact hl (by simpa [Bank.val,he] using h)
    · exact hr (by simpa [Bank.val,he] using h)
def Q (k r x : Int) := x*(k*x+r)/2
def PC (n : Nat) := ∃ c, (n:Int)=Q 3 1 c
def PD (r : Int) (n : Nat) := ∃ c d, (n:Int)=Q 3 1 c+Q 7 r d
def seed (s : Nat) := if s=0 then 1 else 0
def mkC (s bits : Nat) (hs : s<256) (xs : List Int)
    (eq : row (Q 3 1) seed s xs = bits) : Slot PC :=
  ⟨s,bits,by
    intro i h
    rw [← eq] at h
    obtain ⟨c,u,j,hj,ee⟩ := row_sound _ _ _ hs _ _ h
    by_cases hu : u=0
    · subst u
      have hz : j=0 := by simpa [seed,Nat.testBit_one_eq_true_iff_self_eq_zero] using hj
      subst j
      exact ⟨c,by simpa using ee⟩
    · simp [seed,hu] at hj⟩
def mkD (r : Int) (b : Bank PC) (s bits : Nat) (hs : s<256) (xs : List Int)
    (eq : row (Q 7 r) b.val s xs = bits) : Slot (PD r) :=
  ⟨s,bits,by
    intro i h
    rw [← eq] at h
    obtain ⟨d,u,j,hj,ee⟩ := row_sound _ _ _ hs _ _ h
    obtain ⟨c,hc⟩ := b.ok u j hj
    exact ⟨c,d,by omega⟩⟩
def T (p : Nat × Nat) := t p.1 p.2
def bound (r : Int) := if r=1 then 7654105 else 7654104
def CE (s : Nat) (r : Int) : Nat := (((2^((bound r-s)/256+1))-1) >>> (if s=0 then 1 else 0)) <<< (if s=0 then 1 else 0)
theorem finish (s i : Nat) (r : Int) (hn : 0<256*i+s) (hb : 256*i+s≤bound r)
    (b : Bank (PD r)) (hs : s<256) (xs : List (Nat × Nat))
    (eq : (row T b.val s xs &&& CE s r) = CE s r) :
    Represented (256*i+s:Nat) r := by
  have hi : i < (bound r-s)/256+1 := by omega
  have bit : (CE s r).testBit i = true := by
    by_cases hz : s=0
    · subst s
      have hi0 : 1≤i := by omega
      have hsub : 1 + (i-1)=i := by omega
      have hi' : i < bound r/256+1 := by simpa using hi
      simp [CE,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
        Nat.testBit_two_pow_sub_one,hsub,hi',hi0]
    · simp [CE,hz,Nat.testBit_two_pow_sub_one,hi]
  have hh := congrArg (fun z : Nat => z.testBit i) eq
  simp only [Nat.testBit_and,bit,Bool.and_true] at hh
  obtain ⟨p,u,j,hj,ee⟩ := row_sound _ _ _ hs _ _ hh
  obtain ⟨c,d,hc⟩ := b.ok u j hj
  exact ⟨p.1,p.2,c,d,by change _=T p+Q 3 1 c+Q 7 r d; omega⟩
end Rows

