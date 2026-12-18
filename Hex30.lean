import Std
set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace H30
abbrev C := Int × Int
def test (P : Prop) [Decidable P] : Nat := if P then 1 else 0
theorem test_le (P : Prop) [Decidable P] : test P ≤ 1 := by simp [test]; split <;> omega
def ds : List C := [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def off (p d : C) : C := (p.1+d.1,p.2+d.2)
def deg (s : List C) (p : C) :=
  test (off p (1,0) ∈ s) + test (off p (0,1) ∈ s) +
  test (off p (-1,1) ∈ s) + test (off p (-1,0) ∈ s) +
  test (off p (0,-1) ∈ s) + test (off p (1,-1) ∈ s)
def eqs {α} (f : α → Nat) (s : List α) (k : Nat) := s.filter (fun p => f p == k)
abbrev allowed (i : Nat) : Prop := i=1 ∨ i=2 ∨ i=4 ∨ i=5 ∨ i=6
theorem partition {α} (f : α → Nat) (s : List α) (h : ∀ p∈s, allowed (f p)) :
  s.length = (eqs f s 1).length + (eqs f s 2).length + (eqs f s 4).length +
    (eqs f s 5).length + (eqs f s 6).length := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    have z := ih (fun p hp => h p (by simp [hp]))
    rcases h a (by simp) with h'|h'|h'|h'|h' <;> simp [eqs,h'] at * <;> omega

def hi (s : List C) := eqs (deg s) s 4 ++ eqs (deg s) s 5 ++ eqs (deg s) s 6
def ctr (s : List C) := eqs (deg s) s 6
def sup (Cen H : List C) := ∀ p∈Cen, ∀ d∈ (0,0)::ds, off p d ∈ H
theorem inHi (s : List C) (h : ∀ p∈s, allowed (deg s p)) {p} (hp : p∈s)
    (hg : 3 ≤ deg s p) : p∈hi s := by
  rcases h p hp with a|a|a|a|a <;> first | omega | simp [hi,eqs,hp,a]

theorem subcard {α} [DecidableEq α] (xs ys : List α) (hn : xs.Nodup)
    (sub : ∀ p∈xs, p∈ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ht,nd⟩ := List.nodup_cons.mp hn
    have ha := sub a (by simp)
    have hc := ih (ys.erase a) nd (by
      intro p hp; exact (List.mem_erase_of_ne (by intro e; subst p; contradiction)).2 (sub p (by simp [hp])))
    have hh := List.length_erase_of_mem ha
    have pos := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

def cnt {α} (s : List α) (f : α → Bool) := (s.filter f).length
theorem inc {α} (s : List α) (f g h : α → Bool) :
  cnt s f + cnt s g + cnt s h ≤ s.length + cnt s (fun a => f a && g a) +
    cnt s (fun a => f a && h a) + cnt s (fun a => g a && h a) := by
  induction s with
  | nil => simp [cnt]
  | cons a t ih =>
    cases e : f a <;> cases j : g a <;> cases k : h a <;>
      simp [cnt,e,j,k] at * <;> omega

theorem uniq {α} (s : List α) (nd : s.Nodup) (f : α → Bool)
    (u : ∀ a b, f a = true → f b = true → a=b) : cnt s f ≤ 1 := by
  induction s with
  | nil => simp [cnt]
  | cons a t ih =>
    obtain ⟨hm,hn⟩ := List.nodup_cons.mp nd
    cases e : f a with
    | false => simpa [cnt,e] using ih hn
    | true =>
      have ez : t.filter f = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        cases j : f b with
        | false => decide
        | true => exact False.elim (hm (u a b e j ▸ hb))
      simp [cnt,e,ez]

def thin (s : List C) (f : C → Int) := ∀ z, cnt s (fun p => f p == z) ≤ 2
theorem axes (s : List C) (nd : s.Nodup) (len : s.length ≤ 5) :
  thin s Prod.fst ∨ thin s Prod.snd ∨ thin s (fun p => p.1+p.2) := by
  classical
  apply Classical.byContradiction
  intro e
  simp only [thin,not_or,Classical.not_forall] at e
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := e
  let X (p : C) := p.1 == a
  let Y (p : C) := p.2 == b
  let Z (p : C) := p.1+p.2 == c
  have i := inc s X Y Z
  have xy := uniq s nd (fun p => X p && Y p) (by
    intro ⟨x,y⟩ ⟨u,v⟩; simp [X,Y]; grind)
  have xz := uniq s nd (fun p => X p && Z p) (by
    intro ⟨x,y⟩ ⟨u,v⟩; simp [X,Z]; grind)
  have yz := uniq s nd (fun p => Y p && Z p) (by
    intro ⟨x,y⟩ ⟨u,v⟩; simp [Y,Z]; grind)
  change ¬cnt s X ≤ 2 at ha
  change ¬cnt s Y ≤ 2 at hb
  change ¬cnt s Z ≤ 2 at hc
  omega

theorem support (s : List C) (h : ∀ p∈s, allowed (deg s p)) : sup (ctr s) (hi s) := by
  intro p hp d hd
  obtain ⟨hm,hg⟩ := List.mem_filter.mp hp
  have hg : deg s p = 6 := by simpa using hg
  unfold deg at hg
  have le1 := test_le (off p (1,0) ∈ s)
  have le2 := test_le (off p (0,1) ∈ s)
  have le3 := test_le (off p (-1,1) ∈ s)
  have le4 := test_le (off p (-1,0) ∈ s)
  have le5 := test_le (off p (0,-1) ∈ s)
  have le6 := test_le (off p (1,-1) ∈ s)
  have n0 : off p (0,0) ∈ s := by simpa [off] using hm
  have n1 : off p (1,0) ∈ s := by
    apply Classical.byContradiction; intro no
    have z : test (off p (1,0) ∈ s) = 0 := by simp [test,no]
    omega
  have n2 : off p (0,1) ∈ s := by
    apply Classical.byContradiction; intro no
    have z : test (off p (0,1) ∈ s) = 0 := by simp [test,no]
    omega
  have n3 : off p (-1,1) ∈ s := by
    apply Classical.byContradiction; intro no
    have z : test (off p (-1,1) ∈ s) = 0 := by simp [test,no]
    omega
  have n4 : off p (-1,0) ∈ s := by
    apply Classical.byContradiction; intro no
    have z : test (off p (-1,0) ∈ s) = 0 := by simp [test,no]
    omega
  have n5 : off p (0,-1) ∈ s := by
    apply Classical.byContradiction; intro no
    have z : test (off p (0,-1) ∈ s) = 0 := by simp [test,no]
    omega
  have n6 : off p (1,-1) ∈ s := by
    apply Classical.byContradiction; intro no
    have z : test (off p (1,-1) ∈ s) = 0 := by simp [test,no]
    omega
  simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply inHi s h n0
    unfold deg
    have z0 : test (off (off p (0,0)) (1,0) ∈ s) = 1 := by
      have eq : off (off p (0,0)) (1,0) = off p (1,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n1]
    have z1 : test (off (off p (0,0)) (0,1) ∈ s) = 1 := by
      have eq : off (off p (0,0)) (0,1) = off p (0,1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n2]
    have z2 : test (off (off p (0,0)) (-1,1) ∈ s) = 1 := by
      have eq : off (off p (0,0)) (-1,1) = off p (-1,1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n3]
    have z3 : test (off (off p (0,0)) (-1,0) ∈ s) = 1 := by
      have eq : off (off p (0,0)) (-1,0) = off p (-1,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n4]
    have z4 : test (off (off p (0,0)) (0,-1) ∈ s) = 1 := by
      have eq : off (off p (0,0)) (0,-1) = off p (0,-1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n5]
    have z5 : test (off (off p (0,0)) (1,-1) ∈ s) = 1 := by
      have eq : off (off p (0,0)) (1,-1) = off p (1,-1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n6]
    omega
  · apply inHi s h n1
    unfold deg
    have z2 : test (off (off p (1,0)) (-1,1) ∈ s) = 1 := by
      have eq : off (off p (1,0)) (-1,1) = off p (0,1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n2]
    have z3 : test (off (off p (1,0)) (-1,0) ∈ s) = 1 := by
      have eq : off (off p (1,0)) (-1,0) = off p (0,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n0]
    have z4 : test (off (off p (1,0)) (0,-1) ∈ s) = 1 := by
      have eq : off (off p (1,0)) (0,-1) = off p (1,-1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n6]
    omega
  · apply inHi s h n2
    unfold deg
    have z3 : test (off (off p (0,1)) (-1,0) ∈ s) = 1 := by
      have eq : off (off p (0,1)) (-1,0) = off p (-1,1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n3]
    have z4 : test (off (off p (0,1)) (0,-1) ∈ s) = 1 := by
      have eq : off (off p (0,1)) (0,-1) = off p (0,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n0]
    have z5 : test (off (off p (0,1)) (1,-1) ∈ s) = 1 := by
      have eq : off (off p (0,1)) (1,-1) = off p (1,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n1]
    omega
  · apply inHi s h n3
    unfold deg
    have z0 : test (off (off p (-1,1)) (1,0) ∈ s) = 1 := by
      have eq : off (off p (-1,1)) (1,0) = off p (0,1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n2]
    have z4 : test (off (off p (-1,1)) (0,-1) ∈ s) = 1 := by
      have eq : off (off p (-1,1)) (0,-1) = off p (-1,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n4]
    have z5 : test (off (off p (-1,1)) (1,-1) ∈ s) = 1 := by
      have eq : off (off p (-1,1)) (1,-1) = off p (0,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n0]
    omega
  · apply inHi s h n4
    unfold deg
    have z0 : test (off (off p (-1,0)) (1,0) ∈ s) = 1 := by
      have eq : off (off p (-1,0)) (1,0) = off p (0,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n0]
    have z1 : test (off (off p (-1,0)) (0,1) ∈ s) = 1 := by
      have eq : off (off p (-1,0)) (0,1) = off p (-1,1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n3]
    have z5 : test (off (off p (-1,0)) (1,-1) ∈ s) = 1 := by
      have eq : off (off p (-1,0)) (1,-1) = off p (0,-1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n5]
    omega
  · apply inHi s h n5
    unfold deg
    have z0 : test (off (off p (0,-1)) (1,0) ∈ s) = 1 := by
      have eq : off (off p (0,-1)) (1,0) = off p (1,-1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n6]
    have z1 : test (off (off p (0,-1)) (0,1) ∈ s) = 1 := by
      have eq : off (off p (0,-1)) (0,1) = off p (0,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n0]
    have z2 : test (off (off p (0,-1)) (-1,1) ∈ s) = 1 := by
      have eq : off (off p (0,-1)) (-1,1) = off p (-1,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n4]
    omega
  · apply inHi s h n6
    unfold deg
    have z1 : test (off (off p (1,-1)) (0,1) ∈ s) = 1 := by
      have eq : off (off p (1,-1)) (0,1) = off p (1,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n1]
    have z2 : test (off (off p (1,-1)) (-1,1) ∈ s) = 1 := by
      have eq : off (off p (1,-1)) (-1,1) = off p (0,0) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n0]
    have z3 : test (off (off p (1,-1)) (-1,0) ∈ s) = 1 := by
      have eq : off (off p (1,-1)) (-1,0) = off p (0,-1) := by apply Prod.ext <;> simp [off] <;> omega
      simp [test,eq,n5]
    omega

def swap (p : C) : C := (p.2,p.1)
def skew (p : C) : C := (p.1+p.2,-p.2)
theorem tr (f : C → C) (h1 : ∀ p, f (f p) = p)
    (h2 : ∀ p d, f (off p d) = off (f p) (f d))
    (h3 : ∀ d∈ (0,0)::ds, f d ∈ (0,0)::ds)
    {s H} (hs : sup s H) : sup (s.map f) (H.map f) := by
  intro x hx d hd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have h := hs a ha (f d) (h3 d hd)
  have hh := List.mem_map_of_mem (f := f) h
  rwa [h2,h1] at hh
theorem swapSup {s H} (h : sup s H) : sup (s.map swap) (H.map swap) := by
  apply tr swap (by intro p; rfl) (by intros; rfl) _ h
  decide +revert
theorem skewSup {s H} (h : sup s H) : sup (s.map skew) (H.map skew) := by
  apply tr skew (by intro ⟨a,b⟩; simp [skew]; omega) (by intro ⟨a,b⟩ ⟨c,d⟩; simp [skew,off]; omega) _ h
  decide +revert
theorem ndMap (f : C → C) (inj : ∀ a b, f a = f b → a=b) {s : List C} (nd : s.Nodup) :
  (s.map f).Nodup := nd.map f (by intro a b hab eq; exact hab (inj _ _ eq))
theorem thinMap (f : C → C) {s : List C} (h : thin s (fun p => (f p).1)) :
    thin (s.map f) Prod.fst := by
  intro z; simpa [cnt,List.filter_map,Function.comp_def] using h z

def near (p q : C) := ds.contains (q.1-p.1,q.2-p.2)
inductive Path (s : List C) (r : C) : C → Prop where
| start (h : r∈s) : Path s r r
| step {u v} : Path s r u → v∈s → near u v = true → Path s r v
def Connected (s : List C) := ∃ r∈s, ∀ p∈s, Path s r p
def chk (seen : List C) : List C → Bool
| [] => true
| p::t => seen.any (fun q => near q p) && chk (p::seen) t
theorem sound (s : List C) (r : C) (t : List C) :
    ∀ (seen : List C), (∀ p∈seen, Path s r p) →
      (∀ p∈t, p∈s) → chk seen t = true → ∀ p∈t, Path s r p := by
  induction t with
  | nil => simp
  | cons a t ih =>
    intro seen hs hm hc
    have hb := Bool.and_eq_true_iff.mp hc
    obtain ⟨q,hq,he⟩ := List.any_eq_true.mp hb.1
    have ha : Path s r a := .step (hs q hq) (hm a (List.mem_cons_self ..)) he
    have hall : ∀ p∈a::seen, Path s r p := by
      intro p hp; rcases List.mem_cons.mp hp with e|m
      · exact e ▸ ha
      · exact hs p m
    intro p hp; rcases List.mem_cons.mp hp with e|m
    · exact e ▸ ha
    · exact ih (a::seen) hall (fun z hz => hm z (List.mem_cons_of_mem _ hz)) hb.2 p m

def Valid (s : List C) := s.Nodup ∧ Connected s ∧ (∀ p∈s, allowed (deg s p)) ∧
  ∃ k, ∀ j ∈ ([1,2,4,5,6] : List Nat), (eqs (deg s) s j).length = k
def root : C := (6,0)
def tail : List C := [(5,1),(4,2),(4,3),(5,3),(4,4),(3,4),(5,4),(6,2),(4,5),(3,5),(2,5),(2,4),(6,4),(5,5),(7,1),(4,6),(3,6),(2,6),(1,6),(5,6),(4,7),(3,7),(2,7),(1,7),(0,6),(6,6),(4,8),(2,8),(0,8)]
def board := root::tail
theorem connected : Connected board := by
  have hr : root∈board := List.mem_cons_self ..
  refine ⟨root,hr,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with e|m
  · subst p; exact Path.start hr
  · exact sound board root tail [root]
      (by intro v hv; simp at hv; subst v; exact Path.start hr)
      (fun _ h => List.mem_cons_of_mem _ h) (by decide) p m
theorem upper : ∃ s, Valid s ∧ s.length = 30 := by
  refine ⟨board, ⟨by decide +kernel, connected, by decide +kernel, 6, by decide +kernel⟩, rfl⟩

def lx (p q : C) := p.1 < q.1 ∨ (p.1=q.1 ∧ p.2<q.2)
def chain (a : C) : List C → Prop
| [] => True
| b::l => lx a b ∧ chain b l
theorem ltAll (a : C) (l : List C) (h : chain a l) : ∀ p∈l, lx a p := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|ht
    · exact h.1
    · have e := ih b h.2 p ht
      have j := h.1
      unfold lx at *; omega
theorem ndChain (a : C) (l : List C) (h : chain a l) : (a::l).Nodup := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    apply List.nodup_cons.mpr; constructor
    · intro u; have z := ltAll a (b::t) h a u; simp [lx] at z
    · exact ih b h.2
def leP (a b : C) := decide (a.1 < b.1 ∨ (a.1=b.1 ∧ a.2≤b.2))
theorem sorted (s : List C) (nd : s.Nodup) : (s.mergeSort leP).Pairwise lx := by
  have sr := List.pairwise_mergeSort (le := leP)
    (by intro a b c; simp [leP]; omega)
    (by intro a b; simp [leP]; omega) s
  have hn := (List.mergeSort_perm s leP).nodup_iff.mpr nd
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  have e := List.pairwise_iff_getElem.mp sr i j hi hj ij
  have ne := List.pairwise_iff_getElem.mp hn i j hi hj ij
  simp only [leP,decide_eq_true_eq] at e
  rcases e with h|⟨h,h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨h,?_⟩
    have nw : (s.mergeSort leP)[i].2 ≠ (s.mergeSort leP)[j].2 := fun eq => ne (Prod.ext h eq)
    omega

theorem cntCons {α} (a : α) (s : List α) (f : α → Bool) :
 cnt (a::s) f = (if f a then 1 else 0) + cnt s f := by cases e : f a <;> simp [cnt,e,Nat.add_comm]
theorem cntNil {α} (f : α → Bool) : cnt [] f = 0 := rfl

theorem sh1 (p0 : C) (H : List C) (h : sup [p0] H)
    : 3 < H.length := by
  have m0 := h p0 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p0 (1,-1)),(off p0 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p0 (1,-1)),(off p0 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    )
  change 7 ≤ H.length at sub
  omega

theorem sh11 (p0 p1 : C) (H : List C) (h : sup [p0,p1] H)
    (c1 : p0.1 < p1.1)
    : 6 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p1 (1,-1)),(off p1 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p1 (1,-1)),(off p1 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    )
  change 10 ≤ H.length at sub
  omega

theorem sh111 (p0 p1 p2 : C) (H : List C) (h : sup [p0,p1,p2] H)
    (c1 : p0.1 < p1.1)
    (c2 : p1.1 < p2.1)
    : 9 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p2 (1,-1)),(off p2 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p2 (1,-1)),(off p2 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    )
  change 13 ≤ H.length at sub
  omega

theorem sh1111 (p0 p1 p2 p3 : C) (H : List C) (h : sup [p0,p1,p2,p3] H)
    (c1 : p0.1 < p1.1)
    (c2 : p1.1 < p2.1)
    (c3 : p2.1 < p3.1)
    : 12 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p3 (1,-1)),(off p3 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p3 (1,-1)),(off p3 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    )
  change 16 ≤ H.length at sub
  omega

theorem sh11111 (p0 p1 p2 p3 p4 : C) (H : List C) (h : sup [p0,p1,p2,p3,p4] H)
    (c1 : p0.1 < p1.1)
    (c2 : p1.1 < p2.1)
    (c3 : p2.1 < p3.1)
    (c4 : p3.1 < p4.1)
    : 15 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have m4 := h p4 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p4 (0,-1)),(off p4 (0,0)),(off p4 (0,1)),(off p4 (1,-1)),(off p4 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p4 (0,-1)),(off p4 (0,0)),(off p4 (0,1)),(off p4 (1,-1)),(off p4 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    )
  change 19 ≤ H.length at sub
  omega

theorem sh1112 (p0 p1 p2 p3 p4 : C) (H : List C) (h : sup [p0,p1,p2,p3,p4] H)
    (c1 : p0.1 < p1.1)
    (c2 : p1.1 < p2.1)
    (c3 : p2.1 < p3.1)
    (c4 : p3.1 = p4.1 ∧ p3.2 < p4.2)
    : 15 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have m4 := h p4 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p4 (0,0)),(off p4 (0,1)),(off p3 (1,-1)),(off p3 (1,0)),(off p4 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p4 (0,0)),(off p4 (0,1)),(off p3 (1,-1)),(off p3 (1,0)),(off p4 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    )
  change 18 ≤ H.length at sub
  omega

theorem sh112 (p0 p1 p2 p3 : C) (H : List C) (h : sup [p0,p1,p2,p3] H)
    (c1 : p0.1 < p1.1)
    (c2 : p1.1 < p2.1)
    (c3 : p2.1 = p3.1 ∧ p2.2 < p3.2)
    : 12 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p3 (0,0)),(off p3 (0,1)),(off p2 (1,-1)),(off p2 (1,0)),(off p3 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p3 (0,0)),(off p3 (0,1)),(off p2 (1,-1)),(off p2 (1,0)),(off p3 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    )
  change 15 ≤ H.length at sub
  omega

theorem sh1121 (p0 p1 p2 p3 p4 : C) (H : List C) (h : sup [p0,p1,p2,p3,p4] H)
    (c1 : p0.1 < p1.1)
    (c2 : p1.1 < p2.1)
    (c3 : p2.1 = p3.1 ∧ p2.2 < p3.2)
    (c4 : p3.1 < p4.1)
    : 15 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have m4 := h p4 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p3 (0,0)),(off p3 (0,1)),(off p4 (0,-1)),(off p4 (0,0)),(off p4 (0,1)),(off p4 (1,-1)),(off p4 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p3 (0,0)),(off p3 (0,1)),(off p4 (0,-1)),(off p4 (0,0)),(off p4 (0,1)),(off p4 (1,-1)),(off p4 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    )
  change 17 ≤ H.length at sub
  omega

theorem sh12 (p0 p1 p2 : C) (H : List C) (h : sup [p0,p1,p2] H)
    (c1 : p0.1 < p1.1)
    (c2 : p1.1 = p2.1 ∧ p1.2 < p2.2)
    : 9 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p2 (0,0)),(off p2 (0,1)),(off p1 (1,-1)),(off p1 (1,0)),(off p2 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p2 (0,0)),(off p2 (0,1)),(off p1 (1,-1)),(off p1 (1,0)),(off p2 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    )
  change 12 ≤ H.length at sub
  omega

theorem sh121 (p0 p1 p2 p3 : C) (H : List C) (h : sup [p0,p1,p2,p3] H)
    (c1 : p0.1 < p1.1)
    (c2 : p1.1 = p2.1 ∧ p1.2 < p2.2)
    (c3 : p2.1 < p3.1)
    : 12 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p3 (1,-1)),(off p3 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p3 (1,-1)),(off p3 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    )
  change 14 ≤ H.length at sub
  omega

theorem sh1211 (p0 p1 p2 p3 p4 : C) (H : List C) (h : sup [p0,p1,p2,p3,p4] H)
    (c1 : p0.1 < p1.1)
    (c2 : p1.1 = p2.1 ∧ p1.2 < p2.2)
    (c3 : p2.1 < p3.1)
    (c4 : p3.1 < p4.1)
    : 15 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have m4 := h p4 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p4 (0,-1)),(off p4 (0,0)),(off p4 (0,1)),(off p4 (1,-1)),(off p4 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p4 (0,-1)),(off p4 (0,0)),(off p4 (0,1)),(off p4 (1,-1)),(off p4 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    )
  change 17 ≤ H.length at sub
  omega

theorem sh122 (p0 p1 p2 p3 p4 : C) (H : List C) (h : sup [p0,p1,p2,p3,p4] H)
    (c1 : p0.1 < p1.1)
    (c2 : p1.1 = p2.1 ∧ p1.2 < p2.2)
    (c3 : p2.1 < p3.1)
    (c4 : p3.1 = p4.1 ∧ p3.2 < p4.2)
    : 15 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have m4 := h p4 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p4 (0,0)),(off p4 (0,1)),(off p3 (1,-1)),(off p3 (1,0)),(off p4 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p0 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p0 (0,1)),(off p1 (0,-1)),(off p1 (0,0)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p4 (0,0)),(off p4 (0,1)),(off p3 (1,-1)),(off p3 (1,0)),(off p4 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    )
  change 16 ≤ H.length at sub
  omega

theorem sh2 (p0 p1 : C) (H : List C) (h : sup [p0,p1] H)
    (c1 : p0.1 = p1.1 ∧ p0.2 < p1.2)
    : 6 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p0 (1,-1)),(off p0 (1,0)),(off p1 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p0 (1,-1)),(off p0 (1,0)),(off p1 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    )
  change 10 ≤ H.length at sub
  omega

theorem sh21 (p0 p1 p2 : C) (H : List C) (h : sup [p0,p1,p2] H)
    (c1 : p0.1 = p1.1 ∧ p0.2 < p1.2)
    (c2 : p1.1 < p2.1)
    : 9 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p2 (1,-1)),(off p2 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p2 (1,-1)),(off p2 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    )
  change 12 ≤ H.length at sub
  omega

theorem sh211 (p0 p1 p2 p3 : C) (H : List C) (h : sup [p0,p1,p2,p3] H)
    (c1 : p0.1 = p1.1 ∧ p0.2 < p1.2)
    (c2 : p1.1 < p2.1)
    (c3 : p2.1 < p3.1)
    : 12 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p3 (1,-1)),(off p3 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p3 (1,-1)),(off p3 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    )
  change 15 ≤ H.length at sub
  omega

theorem sh2111 (p0 p1 p2 p3 p4 : C) (H : List C) (h : sup [p0,p1,p2,p3,p4] H)
    (c1 : p0.1 = p1.1 ∧ p0.2 < p1.2)
    (c2 : p1.1 < p2.1)
    (c3 : p2.1 < p3.1)
    (c4 : p3.1 < p4.1)
    : 15 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have m4 := h p4 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p4 (0,-1)),(off p4 (0,0)),(off p4 (0,1)),(off p4 (1,-1)),(off p4 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p3 (0,1)),(off p4 (0,-1)),(off p4 (0,0)),(off p4 (0,1)),(off p4 (1,-1)),(off p4 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    )
  change 18 ≤ H.length at sub
  omega

theorem sh212 (p0 p1 p2 p3 p4 : C) (H : List C) (h : sup [p0,p1,p2,p3,p4] H)
    (c1 : p0.1 = p1.1 ∧ p0.2 < p1.2)
    (c2 : p1.1 < p2.1)
    (c3 : p2.1 < p3.1)
    (c4 : p3.1 = p4.1 ∧ p3.2 < p4.2)
    : 15 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have m4 := h p4 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p4 (0,0)),(off p4 (0,1)),(off p3 (1,-1)),(off p3 (1,0)),(off p4 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p2 (0,1)),(off p3 (0,-1)),(off p3 (0,0)),(off p4 (0,0)),(off p4 (0,1)),(off p3 (1,-1)),(off p3 (1,0)),(off p4 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    )
  change 17 ≤ H.length at sub
  omega

theorem sh22 (p0 p1 p2 p3 : C) (H : List C) (h : sup [p0,p1,p2,p3] H)
    (c1 : p0.1 = p1.1 ∧ p0.2 < p1.2)
    (c2 : p1.1 < p2.1)
    (c3 : p2.1 = p3.1 ∧ p2.2 < p3.2)
    : 12 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p3 (0,0)),(off p3 (0,1)),(off p2 (1,-1)),(off p2 (1,0)),(off p3 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p3 (0,0)),(off p3 (0,1)),(off p2 (1,-1)),(off p2 (1,0)),(off p3 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    )
  change 14 ≤ H.length at sub
  omega

theorem sh221 (p0 p1 p2 p3 p4 : C) (H : List C) (h : sup [p0,p1,p2,p3,p4] H)
    (c1 : p0.1 = p1.1 ∧ p0.2 < p1.2)
    (c2 : p1.1 < p2.1)
    (c3 : p2.1 = p3.1 ∧ p2.2 < p3.2)
    (c4 : p3.1 < p4.1)
    : 15 < H.length := by
  have m0 := h p0 (by simp)
  have m1 := h p1 (by simp)
  have m2 := h p2 (by simp)
  have m3 := h p3 (by simp)
  have m4 := h p4 (by simp)
  have hc : chain (off p0 (-1,0)) [(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p3 (0,0)),(off p3 (0,1)),(off p4 (0,-1)),(off p4 (0,0)),(off p4 (0,1)),(off p4 (1,-1)),(off p4 (1,0))] := by
    simp only [chain,lx,off]
    repeat' apply And.intro
    all_goals first | trivial | (left; omega) | (right; constructor <;> first | trivial | omega)
  have sub := subcard [(off p0 (-1,0)),(off p1 (-1,0)),(off p1 (-1,1)),(off p0 (0,-1)),(off p0 (0,0)),(off p1 (0,0)),(off p1 (0,1)),(off p2 (0,-1)),(off p2 (0,0)),(off p3 (0,0)),(off p3 (0,1)),(off p4 (0,-1)),(off p4 (0,0)),(off p4 (0,1)),(off p4 (1,-1)),(off p4 (1,0))] H (ndChain _ _ hc) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m0 _ (by decide)
    · exact m0 _ (by decide)
    · exact m1 _ (by decide)
    · exact m1 _ (by decide)
    · exact m2 _ (by decide)
    · exact m2 _ (by decide)
    · exact m3 _ (by decide)
    · exact m3 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    · exact m4 _ (by decide)
    )
  change 16 ≤ H.length at sub
  omega

theorem case1 (p0 : C) (H : List C) (sp : sup [p0] H) (ord : [p0].Pairwise lx) (th : thin [p0] Prod.fst) : 3 < H.length := by
  exact sh1 p0 H sp 

theorem case2 (p0 p1 : C) (H : List C) (sp : sup [p0,p1] H) (ord : [p0,p1].Pairwise lx) (th : thin [p0,p1] Prod.fst) : 6 < H.length := by
  have v1 := List.pairwise_iff_getElem.mp ord 0 1 (by simp) (by simp) (by decide)
  change p0.1 < p1.1 ∨ p0.1 = p1.1 ∧ p0.2 < p1.2 at v1
  by_cases e1 : p0.1 = p1.1
  ·
    exact sh2 p0 p1 H sp (by omega)
  ·
    exact sh11 p0 p1 H sp (by omega)

theorem case3 (p0 p1 p2 : C) (H : List C) (sp : sup [p0,p1,p2] H) (ord : [p0,p1,p2].Pairwise lx) (th : thin [p0,p1,p2] Prod.fst) : 9 < H.length := by
  have v1 := List.pairwise_iff_getElem.mp ord 0 1 (by simp) (by simp) (by decide)
  change p0.1 < p1.1 ∨ p0.1 = p1.1 ∧ p0.2 < p1.2 at v1
  have v2 := List.pairwise_iff_getElem.mp ord 1 2 (by simp) (by simp) (by decide)
  change p1.1 < p2.1 ∨ p1.1 = p2.1 ∧ p1.2 < p2.2 at v2
  by_cases e1 : p0.1 = p1.1
  ·
    by_cases e2 : p1.1 = p2.1
    · have z := th p2.1
      simp only [cntCons,cntNil] at z
      simp [e1,e2] at z <;> omega
    ·
      exact sh21 p0 p1 p2 H sp (by omega) (by omega)
  ·
    by_cases e2 : p1.1 = p2.1
    ·
      exact sh12 p0 p1 p2 H sp (by omega) (by omega)
    ·
      exact sh111 p0 p1 p2 H sp (by omega) (by omega)

theorem case4 (p0 p1 p2 p3 : C) (H : List C) (sp : sup [p0,p1,p2,p3] H) (ord : [p0,p1,p2,p3].Pairwise lx) (th : thin [p0,p1,p2,p3] Prod.fst) : 12 < H.length := by
  have v1 := List.pairwise_iff_getElem.mp ord 0 1 (by simp) (by simp) (by decide)
  change p0.1 < p1.1 ∨ p0.1 = p1.1 ∧ p0.2 < p1.2 at v1
  have v2 := List.pairwise_iff_getElem.mp ord 1 2 (by simp) (by simp) (by decide)
  change p1.1 < p2.1 ∨ p1.1 = p2.1 ∧ p1.2 < p2.2 at v2
  have v3 := List.pairwise_iff_getElem.mp ord 2 3 (by simp) (by simp) (by decide)
  change p2.1 < p3.1 ∨ p2.1 = p3.1 ∧ p2.2 < p3.2 at v3
  by_cases e1 : p0.1 = p1.1
  ·
    by_cases e2 : p1.1 = p2.1
    · have z := th p2.1
      simp only [cntCons,cntNil] at z
      simp [e1,e2] at z <;> omega
    ·
      by_cases e3 : p2.1 = p3.1
      ·
        exact sh22 p0 p1 p2 p3 H sp (by omega) (by omega) (by omega)
      ·
        exact sh211 p0 p1 p2 p3 H sp (by omega) (by omega) (by omega)
  ·
    by_cases e2 : p1.1 = p2.1
    ·
      by_cases e3 : p2.1 = p3.1
      · have z := th p3.1
        simp only [cntCons,cntNil] at z
        simp [e2,e3] at z <;> omega
      ·
        exact sh121 p0 p1 p2 p3 H sp (by omega) (by omega) (by omega)
    ·
      by_cases e3 : p2.1 = p3.1
      ·
        exact sh112 p0 p1 p2 p3 H sp (by omega) (by omega) (by omega)
      ·
        exact sh1111 p0 p1 p2 p3 H sp (by omega) (by omega) (by omega)

theorem case5 (p0 p1 p2 p3 p4 : C) (H : List C) (sp : sup [p0,p1,p2,p3,p4] H) (ord : [p0,p1,p2,p3,p4].Pairwise lx) (th : thin [p0,p1,p2,p3,p4] Prod.fst) : 15 < H.length := by
  have v1 := List.pairwise_iff_getElem.mp ord 0 1 (by simp) (by simp) (by decide)
  change p0.1 < p1.1 ∨ p0.1 = p1.1 ∧ p0.2 < p1.2 at v1
  have v2 := List.pairwise_iff_getElem.mp ord 1 2 (by simp) (by simp) (by decide)
  change p1.1 < p2.1 ∨ p1.1 = p2.1 ∧ p1.2 < p2.2 at v2
  have v3 := List.pairwise_iff_getElem.mp ord 2 3 (by simp) (by simp) (by decide)
  change p2.1 < p3.1 ∨ p2.1 = p3.1 ∧ p2.2 < p3.2 at v3
  have v4 := List.pairwise_iff_getElem.mp ord 3 4 (by simp) (by simp) (by decide)
  change p3.1 < p4.1 ∨ p3.1 = p4.1 ∧ p3.2 < p4.2 at v4
  by_cases e1 : p0.1 = p1.1
  ·
    by_cases e2 : p1.1 = p2.1
    · have z := th p2.1
      simp only [cntCons,cntNil] at z
      simp [e1,e2] at z <;> omega
    ·
      by_cases e3 : p2.1 = p3.1
      ·
        by_cases e4 : p3.1 = p4.1
        · have z := th p4.1
          simp only [cntCons,cntNil] at z
          simp [e3,e4] at z <;> omega
        ·
          exact sh221 p0 p1 p2 p3 p4 H sp (by omega) (by omega) (by omega) (by omega)
      ·
        by_cases e4 : p3.1 = p4.1
        ·
          exact sh212 p0 p1 p2 p3 p4 H sp (by omega) (by omega) (by omega) (by omega)
        ·
          exact sh2111 p0 p1 p2 p3 p4 H sp (by omega) (by omega) (by omega) (by omega)
  ·
    by_cases e2 : p1.1 = p2.1
    ·
      by_cases e3 : p2.1 = p3.1
      · have z := th p3.1
        simp only [cntCons,cntNil] at z
        simp [e2,e3] at z <;> omega
      ·
        by_cases e4 : p3.1 = p4.1
        ·
          exact sh122 p0 p1 p2 p3 p4 H sp (by omega) (by omega) (by omega) (by omega)
        ·
          exact sh1211 p0 p1 p2 p3 p4 H sp (by omega) (by omega) (by omega) (by omega)
    ·
      by_cases e3 : p2.1 = p3.1
      ·
        by_cases e4 : p3.1 = p4.1
        · have z := th p4.1
          simp only [cntCons,cntNil] at z
          simp [e3,e4] at z <;> omega
        ·
          exact sh1121 p0 p1 p2 p3 p4 H sp (by omega) (by omega) (by omega) (by omega)
      ·
        by_cases e4 : p3.1 = p4.1
        ·
          exact sh1112 p0 p1 p2 p3 p4 H sp (by omega) (by omega) (by omega) (by omega)
        ·
          exact sh11111 p0 p1 p2 p3 p4 H sp (by omega) (by omega) (by omega) (by omega)

theorem thinBound {s H : List C} (nd : s.Nodup) (sp : sup s H)
    (th : thin s Prod.fst) (lo : 0 < s.length) (hi : s.length ≤ 5) : 3*s.length < H.length := by
  let t := s.mergeSort leP
  have pm : t.Perm s := List.mergeSort_perm s leP
  have so : t.Pairwise lx := sorted s nd
  have pr : sup t H := fun p hp => sp p (pm.mem_iff.mp hp)
  have mt : thin t Prod.fst := fun z => by
    have e := (pm.filter (fun p => p.1 == z)).length_eq
    simpa [cnt,e] using th z
  have lt := pm.length_eq
  rw [← lt] at lo hi ⊢
  match t with
  | [] => simp at lo
  | [a] => exact case1 a H pr so mt
  | [a,b] => exact case2 a b H pr so mt
  | [a,b,c] => exact case3 a b c H pr so mt
  | [a,b,c,d] => exact case4 a b c d H pr so mt
  | [a,b,c,d,e] => exact case5 a b c d e H pr so mt
  | _::_::_::_::_::_::_ => simp at hi <;> omega
theorem expand {s H : List C} (nd : s.Nodup) (sp : sup s H) (lo : 0 < s.length) (hi : s.length ≤ 5) :
    3*s.length < H.length := by
  rcases axes s nd hi with a|b|c
  · exact thinBound nd sp a lo hi
  · have inj : ∀ p q, swap p = swap q → p=q := by intro ⟨x,y⟩ ⟨u,v⟩; simp [swap]; grind
    simpa using thinBound (ndMap swap inj nd) (swapSup sp) (thinMap swap b) (by simpa) (by simpa)
  · have inj : ∀ p q, skew p = skew q → p=q := by intro ⟨x,y⟩ ⟨u,v⟩; simp [skew]; grind
    simpa using thinBound (ndMap skew inj nd) (skewSup sp) (thinMap skew c) (by simpa) (by simpa)
theorem lower {s : List C} (v : Valid s) : 30 ≤ s.length := by
  obtain ⟨nd,⟨a,ha,_⟩,hw,k,hk⟩ := v
  have h1 := hk 1 (by decide)
  have h2 := hk 2 (by decide)
  have h4 := hk 4 (by decide)
  have h5 := hk 5 (by decide)
  have h6 := hk 6 (by decide)
  have n := partition (deg s) s hw
  have hl : (hi s).length = 3*k := by simp [hi,h4,h5,h6]; omega
  have cl : (ctr s).length = k := h6
  have non := List.length_pos_of_mem ha
  have nc : (ctr s).Nodup := nd.sublist List.filter_sublist
  apply Classical.byContradiction
  intro neg
  have fail := expand nc (support s hw) (by omega) (by omega)
  omega
theorem optimum : (∃ s : List C, Valid s ∧ s.length = 30) ∧
    (∀ s : List C, Valid s → 30 ≤ s.length) := ⟨upper, fun _ => lower⟩
#print axioms upper
#print axioms lower
#print axioms optimum
end H30
