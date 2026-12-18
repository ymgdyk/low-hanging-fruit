import Std
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace Sun644
noncomputable section

def table : List (List Nat) := [[577,149,13,79,61,13], [13,61,67,13,467],
  [29,13,167,53,13], [401,127,13,563], [13,131,29], [47,13], [211], [13]]
def primeAt (a b : Nat) := ((table.getD a []).getD b 2)
def t (a b : Nat) : Int := ((3^a * 4^b : Nat) : Int)^2
def H (a b : Nat) : Int := 168*(7654105 - t a b) + 34
def tag (p : Nat) (z : Int) : Nat := ((z % (p:Int)).toNat ^ (p/2)) % p
abbrev separated (p : Nat) : Prop :=
  ∀ i : Fin p, let u : Int := (i.val : Int)
    (i.val ≠ 0 → tag p (7*u*u) = tag p 7) ∧
    tag p (-3*u*u) ≠ tag p 7 ∧
    ((-3*u*u) % (p:Int) = 0 → i.val = 0)
abbrev good (a b : Nat) : Prop :=
  let p := primeAt a b
  t a b > 7654105 ∨ (0 < p ∧ H a b % (p:Int) = 0 ∧
    H a b % ((p:Int)*(p:Int)) ≠ 0 ∧ separated p)
theorem checked : ∀ a : Fin 8, ∀ b : Fin 6, good a.val b.val := by decide +kernel
private theorem residue (k z p : Int) :
    (k*(z%p)*(z%p))%p = (k*z*z)%p := by
  simp only [Int.mul_emod, Int.emod_emod]
private theorem impossible {p : Nat} (hp : 0 < p) {h x y : Int}
    (h0 : h % (p:Int) = 0) (h1 : h % ((p:Int)*(p:Int)) ≠ 0)
    (hs : separated p) (eqn : h = 7*x*x+3*y*y) : False := by
  let P : Int := p
  have hP : 0 < P := by dsimp [P]; omega
  let i : Fin p := ⟨(x%P).toNat, by have := Int.emod_lt_of_pos x hP; omega⟩
  let j : Fin p := ⟨(y%P).toNat, by have := Int.emod_lt_of_pos y hP; omega⟩
  have hi : (i.val:Int) = x%P := by
    exact Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))
  have hj : (j.val:Int) = y%P := by
    exact Int.toNat_of_nonneg (Int.emod_nonneg y (by omega))
  have e : (7*x*x)%P = (-3*y*y)%P := by
    have hh : 7*x*x = h + (-3*y*y) := by grind
    rw [hh, Int.add_emod, h0]; simp
  have ep : (7*(i.val:Int)*i.val)%P = (-3*(j.val:Int)*j.val)%P := by
    rw [hi, hj, residue, residue]; exact e
  have ht : tag p (7*(i.val:Int)*i.val) = tag p (-3*(j.val:Int)*j.val) := by
    unfold tag; rw [ep]
  have ix : i.val = 0 := by
    apply Classical.byContradiction
    intro hx
    exact (hs j).2.1 (ht.symm.trans ((hs i).1 hx))
  have jy : j.val = 0 := by
    apply (hs j).2.2
    rw [← ep, ix]; simp
  have hx : x%P = 0 := by rw [← hi, ix]; rfl
  have hy : y%P = 0 := by rw [← hj, jy]; rfl
  have xx := Int.emod_add_mul_ediv x P
  have yy := Int.emod_add_mul_ediv y P
  rw [hx] at xx; rw [hy] at yy
  apply h1
  apply Int.emod_eq_zero_of_dvd
  refine ⟨7*(x/P)*(x/P) + 3*(y/P)*(y/P), ?_⟩
  have ex : x = P*(x/P) := by omega
  have ey : y = P*(y/P) := by omega
  calc
    h = 7*x*x+3*y*y := eqn
    _ = _ := by
      conv => lhs; rw [ex, ey]
      dsimp [P]
      grind
private theorem evenQ (x k r : Int) (hk : k%2=1) (hr : r%2=1) :
    x*(k*x+r)%2=0 := by
  have e : x%2=0 ∨ x%2=1 := by omega
  rcases e with e | e <;> simp [Int.mul_emod, Int.add_emod,hk,hr,e]
private theorem nonnegQ (x k r : Int) (hr : 0 ≤ r) (hk : r ≤ k) :
    0 ≤ x*(k*x+r) := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx (by have := Int.mul_nonneg (by omega : 0 ≤ k) hx; omega)
  · have hn := Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ -x-1 by omega)
    have hz : k*x+r ≤ 0 := by grind
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) hz

def Represented (n r : Int) : Prop := ∃ (a b : Nat) (c d : Int),
  n = t a b + c*(3*c+1)/2 + d*(7*d+r)/2

theorem witness : ¬ Represented 7654105 3 := by
  rintro ⟨a,b,c,d,eqn⟩
  have ec := evenQ c 3 1 (by decide) (by decide)
  have ed := evenQ d 7 3 (by decide) (by decide)
  have nc := nonnegQ c 3 1 (by decide) (by decide)
  have nd := nonnegQ d 7 3 (by decide) (by decide)
  have bound : t a b ≤ 7654105 := by omega
  let u := 3^a*4^b
  have ub : u ≤ 2766 := by
    change ((u:Int)^2) ≤ 7654105 at bound
    apply Classical.byContradiction
    intro fail
    have hn := Int.mul_nonneg (show 0 ≤ (u:Int)-2767 by omega)
                  (show 0 ≤ (u:Int)+2767 by omega)
    grind
  have ua : 3^a ≤ u := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have ub' : 4^b ≤ u := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have ha : a < 8 := by
    apply Classical.byContradiction
    intro hn
    have := Nat.pow_le_pow_right (n:=3) (by decide) (show 8 ≤ a by omega)
    omega
  have hb : b < 6 := by
    apply Classical.byContradiction
    intro hn
    have := Nat.pow_le_pow_right (n:=4) (by decide) (show 6 ≤ b by omega)
    omega
  rcases checked ⟨a,ha⟩ ⟨b,hb⟩ with big | ⟨hp,h0,h1,hs⟩
  · exact (Int.not_lt_of_ge bound) big
  · apply impossible hp h0 h1 hs (x:=6*c+1) (y:=14*d+3)
    have xc := Int.emod_add_mul_ediv (c*(3*c+1)) 2
    have xd := Int.emod_add_mul_ediv (d*(7*d+3)) 2
    rw [ec] at xc; rw [ed] at xd
    unfold H
    grind

theorem conjecture2_false :
    ¬ (∀ r : Int, (r=1 ∨ r=3) → ∀ n : Int, 0<n → Represented n r) := by
  intro h
  exact witness (h 3 (Or.inr rfl) 7654105 (by decide))

#print axioms witness
#print axioms conjecture2_false
end
end Sun644

