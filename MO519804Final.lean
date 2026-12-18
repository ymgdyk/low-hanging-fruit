import Std

namespace DomMatching
noncomputable section
variable {V : Type}
abbrev Edge (V : Type) := V × V
def ends (M : List (Edge V)) : List V := M.flatMap fun e => [e.1,e.2]
def Mat (G : V → V → Prop) (M : List (Edge V)) : Prop :=
  (ends M).Nodup ∧ ∀ e ∈ M, G e.1 e.2
def Dom (G : V → V → Prop) (D : List V) : Prop :=
  ∀ x, ∃ z ∈ D, x=z ∨ G x z

private theorem maxBound {P : Nat → Prop} (n : Nat) (p0 : P 0) :
    ∃ j, P j ∧ j ≤ n ∧ ∀ i ≤ n, P i → i ≤ j := by
  induction n with
  | zero => exact ⟨0,p0,Nat.le_refl _,by omega⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,h,Nat.le_refl _,fun i hi _ => hi⟩
    · obtain ⟨j,pj,hj,b⟩ := ih
      exact ⟨j,pj,by omega,fun i hi pi => b i (by
        apply Classical.byContradiction
        intro bad
        have : i=n+1 := by omega
        exact h (this ▸ pi)) pi⟩

private theorem endSize (M : List (Edge V)) : (ends M).length=2*M.length := by
  induction M with
  | nil => rfl
  | cons e M ih => simp [ends,List.flatMap_cons] at *; omega

theorem maximum (G : V → V → Prop) (U : List V) (univ : ∀ x, x ∈ U) :
    ∃ M, Mat G M ∧ ∀ N, Mat G N → N.length ≤ M.length := by
  let P (k : Nat) := ∃ M : List (Edge V), Mat G M ∧ M.length=k
  have p0 : P 0 := ⟨[],by simp [Mat, ends],rfl⟩
  obtain ⟨j,⟨M,hM,hm⟩,_,hmx⟩ := maxBound (P:=P) U.length p0
  refine ⟨M,hM,fun N ok => ?_⟩
  have h := ok.1.length_le_of_subset (l₂:=U) (fun x _ => univ x)
  rw [endSize] at h
  exact hm ▸ hmx N.length (by omega) ⟨N,ok,rfl⟩

private theorem augOne {G : V → V → Prop} {M : List (Edge V)} (ok : Mat G M)
    {x y : V} (a : G x y) (neq : x ≠ y) (hx : x ∉ ends M) (hy : y ∉ ends M) :
    Mat G ((x,y)::M) := by
  constructor
  · change (x::y::ends M).Nodup
    simp [List.nodup_cons,neq,hx,hy,ok.1]
  · intro e he
    rcases List.mem_cons.mp he with e | h
    · subst_vars; exact a
    · exact ok.2 _ h

private theorem dropEdge {G : V → V → Prop} (L R : List (Edge V)) (a b : V)
    (ok : Mat G (L++(a,b)::R)) :
    Mat G (L++R) ∧ a ∉ ends (L++R) ∧ b ∉ ends (L++R) := by
  have h := ok.1
  simp [ends,List.nodup_append,List.nodup_cons] at h ⊢
  constructor
  · constructor
    · simp [ends,List.nodup_append]
      grind
    · intro e he
      exact ok.2 e (by simp at he ⊢; grind)
  · grind

private theorem used {M : List (Edge V)} {x : V} :
    x ∈ ends M ↔ ∃ e ∈ M, x=e.1 ∨ x=e.2 := by simp [ends]

theorem one_per_edge (G : V → V → Prop) (sym : ∀ x y, G x y → G y x)
    (irr : ∀ x, ¬G x x) (live : ∀ x, ∃ y, G x y)
    (U : List V) (univ : ∀ x, x ∈ U) :
    ∃ (D : List V) (M : List (Edge V)), Dom G D ∧ Mat G M ∧ D.length=M.length := by
  classical
  obtain ⟨M,ok,mx⟩ := maximum G U univ
  let pref (e : Edge V) := ∃ x, x ∉ ends M ∧ G x e.1
  let pick (e : Edge V) := if pref e then e.1 else e.2
  refine ⟨M.map pick,M,?_,ok,by simp⟩
  intro x
  have both (e : Edge V) (he : e ∈ M) : pick e ∈ M.map pick := List.mem_map_of_mem he
  by_cases covered : x ∈ ends M
  · obtain ⟨e,he,hw⟩ := used.mp covered
    refine ⟨pick e,both e he,?_⟩
    have edge := ok.2 e he
    by_cases h : pref e <;> simp [pick,h] <;> grind
  · obtain ⟨y,xy⟩ := live x
    have matched : y ∈ ends M := by
      apply Classical.byContradiction
      intro hy
      have hn : x ≠ y := by intro e; subst y; exact irr x xy
      have h := mx _ (augOne ok xy hn covered hy)
      simp at h; omega
    obtain ⟨e,he,hw⟩ := used.mp matched
    rcases e with ⟨a,b⟩
    refine ⟨pick (a,b),both _ he,Or.inr ?_⟩
    by_cases h : pref (a,b)
    · simp [pick,h]
      rcases hw with hxa | hxb
      · change y=a at hxa; rw [← hxa]; exact xy
      change y=b at hxb
      rw [hxb] at xy
      obtain ⟨z,hz,za⟩ := h
      by_cases same : z=x
      · simpa [same] using za
      obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp he
      obtain ⟨rest,ha,hb⟩ := dropEdge L R a b ok
      have sub : ∀ v ∈ ends (L++R), v ∈ ends (L++(a,b)::R) := by
        intro v hv; simp [ends] at *; grind
      have av : a ∈ ends (L++(a,b)::R) := by simp [ends]
      have bv : b ∈ ends (L++(a,b)::R) := by simp [ends]
      have ab : a ≠ b := by intro eq; have e : G a b := ok.2 (a,b) (by simp); rw [← eq] at e; exact irr a e
      have zx := augOne rest za (by grind) (fun hz' => hz (sub _ hz')) ha
      have last : Mat G ((x,b)::(z,a)::(L++R)) := by
        apply augOne zx xy (by grind) <;> simp [ends] at * <;> grind
      have longer := mx _ last
      simp at longer; omega
    · simp [pick,h]
      rcases hw with rfl | rfl
      · exact False.elim (h ⟨x,covered,xy⟩)
      · exact xy

-- Directed bipartite edges: sources have colour true and sinks false.
private def Stable (G : V → V → Prop) (M : List (Edge V)) (X : V → Prop) :=
  ∀ x, X x → ∃ N, Mat G N ∧ N.length=M.length ∧ x ∉ ends N ∧
    (∀ f ∈ N, ∃ e ∈ M, f.2=e.2) ∧ (∀ e ∈ M, ¬ X e.1 → e ∈ N)
private def mark (G : V → V → Prop) (M : List (Edge V)) (x : V) :=
  ∃ X, Stable G M X ∧ X x

private theorem maximalMark (G : V → V → Prop) (M : List (Edge V)) :
    Stable G M (mark G M) := by
  intro x
  rintro ⟨X,s,h⟩
  obtain ⟨N,ok,sz,hx,right,left⟩ := s x h
  exact ⟨N,ok,sz,hx,right,fun e he neg => left e he (fun yes => neg ⟨X,s,yes⟩)⟩

private theorem freeMark {G : V → V → Prop} {M : List (Edge V)} (ok : Mat G M)
    {x : V} (free : x ∉ ends M) : mark G M x := by
  refine ⟨(·=x),?_,rfl⟩
  rintro _ rfl
  exact ⟨M,ok,rfl,free,fun e he => ⟨e,he,rfl⟩,fun _ he _ => he⟩

-- If x is marked, every right neighbor is matched to a marked left endpoint.
private theorem closeMark {G : V → V → Prop} (side : V → Bool)
    (col : ∀ a b, G a b → side a = true ∧ side b = false)
    {M : List (Edge V)} (ok : Mat G M) (mx : ∀ N, Mat G N → N.length ≤ M.length)
    {x y : V} (hx : mark G M x) (xy : G x y) :
    ∃ e ∈ M, e.2=y ∧ mark G M e.1 := by
  classical
  obtain ⟨N,nok,sz,hole,rights,keeps⟩ := maximalMark G M x hx
  have xycol := col _ _ xy
  have xny : x≠y := by grind
  have rightMat : ∃ e ∈ M, e.2=y := by
    apply Classical.byContradiction
    intro none
    have free : y ∉ ends N := by
      intro h
      obtain ⟨f,hf,hf'⟩ := used.mp h
      have fcol := col _ _ (nok.2 f hf)
      obtain ⟨e,he,eq⟩ := rights f hf
      apply none; exact ⟨e,he,by grind⟩
    have bigger := mx _ (augOne nok xy xny hole free)
    simp at bigger; omega
  obtain ⟨⟨a,b⟩,he,byeq⟩ := rightMat
  change b=y at byeq
  subst b
  refine ⟨(a,y),he,rfl,?_⟩
  change mark G M a
  by_cases done : mark G M a
  · exact done
  have heN : (a,y) ∈ N := keeps _ he done
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp heN
  obtain ⟨rest,freeA,freeY⟩ := dropEdge L R a y nok
  have sub (v : V) (hv : v ∈ ends (L++R)) : v ∈ ends (L++(a,y)::R) := by
    simp [ends] at *; grind
  let T := (x,y)::(L++R)
  have tok : Mat G T := augOne rest xy xny (fun hz => hole (sub _ hz)) freeY
  have xa : x ≠ a := by intro h; subst a; exact done hx
  have ay := col a y (ok.2 _ he)
  have freeT : a ∉ ends T := by change a ∉ x::y::ends (L++R); simp; grind
  have sizeT : T.length=M.length := by simp [T] at sz ⊢; omega
  let W (v : V) := mark G M v ∨ v=a
  refine ⟨W,?_,Or.inr rfl⟩
  intro z hz
  rcases hz with old | eq
  · obtain ⟨K,ko,kl,kf,kr,keep⟩ := maximalMark G M z old
    exact ⟨K,ko,kl,kf,kr,fun f hf hh => keep f hf (fun h => hh (Or.inl h))⟩
  · subst z
    refine ⟨T,tok,sizeT,freeT,?_,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with hh | hh
      · subst f; exact ⟨(a,y),he,rfl⟩
      · exact rights f (by simp at hh ⊢; grind)
    · intro f hf no
      have hN := keeps f hf (fun p => no (Or.inl p))
      have ne : f.1 ≠ a := fun p => no (Or.inr p)
      simp [T] at *; grind

theorem bipartite_cover (G : V → V → Prop) (side : V → Bool)
    (col : ∀ a b, G a b → side a=true ∧ side b=false)
    (U : List V) (univ : ∀ x, x ∈ U) :
    ∃ (C : List V) (M : List (Edge V)), Mat G M ∧ C.length=M.length ∧
      ∀ x y, G x y → x ∈ C ∨ y ∈ C := by
  classical
  obtain ⟨M,ok,mx⟩ := maximum G U univ
  let pick (e : Edge V) := if mark G M e.1 then e.2 else e.1
  refine ⟨M.map pick,M,ok,by simp,?_⟩
  intro x y xy
  by_cases hx : mark G M x
  · obtain ⟨e,he,hy,hm⟩ := closeMark side col ok mx hx xy
    exact Or.inr (List.mem_map.mpr ⟨e,he,by simp [pick,hm,hy]⟩)
  · have usedX : x ∈ ends M := by
      apply Classical.byContradiction
      intro no
      exact hx (freeMark ok no)
    obtain ⟨e,he,eq⟩ := used.mp usedX
    have colX := col x y xy
    have colE := col _ _ (ok.2 e he)
    have h : e.1=x := by grind
    exact Or.inl (List.mem_map.mpr ⟨e,he,by simp [pick,h,hx]⟩)

#print axioms bipartite_cover

def neigh (U : List V) (A : V → V → Prop) (v : V) : List V := by
  classical
  exact U.filter (fun y => decide (A v y))

private theorem memN {A : V → V → Prop} {U : List V} {v y : V} :
    y ∈ neigh U A v ↔ y ∈ U ∧ A v y := by
  classical
  simp [neigh]

private theorem splitFilter (l : List V) (f : V → Bool) :
    (l.filter fun x => !f x).length + (l.filter f).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l h => cases H : f a <;> simp [H] <;> omega

-- Every positive-minimum-degree graph has gamma <= tau - delta + 2.
private theorem shrinkCover (A : V → V → Prop) (U C : List V) (d : Nat)
    (nd : U.Nodup) (pd : 0<d)
    (deg : ∀ v, d ≤ (neigh U A v).length)
    (out : ∃ v, v ∉ C) (sym : ∀ u v, A u v → A v u)
    (cover : ∀ u v, A u v → u ∈ C ∨ v ∈ C) :
    ∃ D : List V, Dom A D ∧ D.length+d ≤ C.length+2 := by
  classical
  obtain ⟨v,hv⟩ := out
  let B := (neigh U A v).take (d-1)
  have bl : B.length=d-1 := by simp [B,List.length_take,Nat.min_eq_left (by have := deg v; omega : d-1 ≤ (neigh U A v).length)]
  have bsub : ∀ z ∈ B, A v z := by
    intro z hz
    exact (memN.mp ((List.take_sublist ..).subset hz)).2
  have bnd : B.Nodup := List.Nodup.sublist (List.take_sublist ..)
    (List.Nodup.sublist List.filter_sublist nd)
  let D0 := C.filter fun z => !decide (z ∈ B)
  let C1 := C.filter fun z => decide (z ∈ B)
  have le : B.length ≤ C1.length := bnd.length_le_of_subset (fun z hz => by
    have hC := (cover _ _ (bsub _ hz)).resolve_left hv
    simp [C1,hC,hz])
  have tot := splitFilter C (fun z => decide (z ∈ B))
  change D0.length+C1.length=C.length at tot
  refine ⟨v::D0,?_,by simp; omega⟩
  intro z
  by_cases hb : z ∈ B
  · exact ⟨v,by simp,Or.inr (sym _ _ (bsub _ hb))⟩
  by_cases hc : z ∈ C
  · exact ⟨z,by simp [D0,hb,hc],Or.inl rfl⟩
  have found : ∃ w ∈ neigh U A z, w ∉ B := by
    apply Classical.byContradiction
    intro fail
    have ns : (neigh U A z).Nodup := List.Nodup.sublist List.filter_sublist nd
    have sub : neigh U A z ⊆ B := by
      intro w hw
      by_cases wb : w ∈ B
      · exact wb
      · exact False.elim (fail ⟨w,hw,wb⟩)
    have le' := ns.length_le_of_subset sub
    have := deg z
    omega
  obtain ⟨w,hw,wb⟩ := found
  have azw := (memN.mp hw).2
  have wc := (cover _ _ azw).resolve_left hc
  exact ⟨w, by simp [D0,wb,wc],Or.inr azw⟩

-- Unbounded order and degree. No Konig/Hall/Tutte lemma assumed.
theorem bipartite_main (A : V → V → Prop) (U : List V) (univ : ∀ x, x ∈ U)
    (nd : U.Nodup) (size : 3 ≤ U.length) (side : V → Bool)
    (bip : ∀ u v, A u v → side u ≠ side v)
    (sym : ∀ u v, A u v → A v u) (d : Nat) (pd : 0<d)
    (deg : ∀ v, d ≤ (neigh U A v).length) :
    ∃ (D : List V) (M : List (Edge V)), Dom A D ∧ Mat A M ∧
      D.length+d ≤ M.length+2 := by
  let G (u v : V) := A u v ∧ side u = true ∧ side v = false
  obtain ⟨C,M,ok,sz,cv⟩ := bipartite_cover G side (fun _ _ h => h.2) U univ
  have out : ∃ z, z ∉ C := by
    apply Classical.byContradiction
    intro fail
    have sub : U ⊆ C := fun z _ => Classical.byContradiction (fun h => fail ⟨z,h⟩)
    have p := nd.length_le_of_subset sub
    have q := ok.1.length_le_of_subset (l₂:=U) (fun z _ => univ z)
    rw [endSize] at q
    omega
  have cv' : ∀ u v, A u v → u ∈ C ∨ v ∈ C := by
    intro u v av
    have h := bip u v av
    cases a : side u <;> cases b : side v <;> try grind
    all_goals first
      | exact cv _ _ ⟨av,a,b⟩
      | exact (cv _ _ ⟨sym _ _ av,b,a⟩).symm
  obtain ⟨D,dom,le⟩ := shrinkCover A U C d nd pd deg out sym cv'
  exact ⟨D,M,dom,⟨ok.1,fun _ he => (ok.2 _ he).1⟩,by omega⟩

#print axioms bipartite_main

private def minus (U S : List V) : List V := by
  classical
  exact U.filter (fun x => !decide (x∈S))
@[simp] private theorem memMinus (U S : List V) (x : V) :
    x∈minus U S ↔ x∈U ∧ x∉S := by classical simp [minus]
private theorem ndMinus {U : List V} (h : U.Nodup) (S : List V) :
    (minus U S).Nodup := h.sublist List.filter_sublist
private theorem lenMinus {U S : List V} (hu : U.Nodup) (hs : S.Nodup) (sub : S⊆U) :
    (minus U S).length + S.length = U.length := by
  classical
  let F := U.filter (fun x => decide (x∈S))
  have eq : F.length = S.length := Nat.le_antisymm
    ((hu.sublist List.filter_sublist).length_le_of_subset (l₁:=F) (fun x h => (List.mem_filter.mp h).2 |> of_decide_eq_true))
    (hs.length_le_of_subset (fun x h => List.mem_filter.mpr ⟨sub h, by simp [h]⟩))
  have h := splitFilter U (fun x=>decide (x∈S))
  change (minus U S).length+F.length=U.length at h
  omega
private def part (A : V → V → Prop) (U : List V) (D : List V) :=
  ∀ x ∈ U, ∃ z ∈ D, x=z ∨ A x z

private theorem half (A : V → V → Prop) (sym : ∀ u v,A u v→ A v u)
    (irr : ∀ u,¬A u u) (S : List V) (alive : ∀ x∈S, ∃ y∈S, A x y) :
    ∃ D, part A S D ∧ 2*D.length ≤ S.length := by
  let G (p q : {x // x∈S}) := A p.val q.val
  have live (p : {x // x∈S}) : ∃ q, G p q := by
    obtain ⟨q,hq,adj⟩ := alive p.val p.property
    exact ⟨⟨q,hq⟩,adj⟩
  obtain ⟨D,M,dom,ok,sz⟩ := one_per_edge G (fun p q h=>sym _ _ h) (fun p=>irr p.val)
    live S.attach (fun p => List.mem_attach ..)
  have h := ok.1.length_le_of_subset (l₂:=S.attach) (fun p _=> List.mem_attach ..)
  rw [endSize] at h
  refine ⟨D.map Subtype.val,?_,by simpa [sz] using h⟩
  intro x hx
  obtain ⟨z,hz,alt⟩ := dom ⟨x,hx⟩
  refine ⟨z.val,List.mem_map_of_mem hz,?_⟩
  rcases alt with alt|alt
  · exact Or.inl (congrArg Subtype.val alt)
  · exact Or.inr alt

-- Match residual targets if they share a possible dominator. Unmatched
-- targets have pairwise disjoint neighborhoods, with no hypothesis on I.
private theorem pairCommon (A : V → V → Prop) (U I : List V) (allU : ∀ x, x∈U)
    (nd : I.Nodup) :
    ∃ D H, part A I D ∧ H⊆I ∧ H.Nodup ∧ 2*D.length = I.length+H.length ∧
      ∀ x∈H, ∀ y∈H, x≠y → ∀ z, A x z → ¬A y z := by
  classical
  let G (x y : V) := x∈I ∧ y∈I ∧ x≠y ∧ ∃ z, A x z ∧ A y z
  obtain ⟨M,ok,mx⟩ := maximum G U allU
  let H := minus I (ends M)
  have inc : ends M ⊆ I := by
    intro x hx
    obtain ⟨e,he,h⟩ := used.mp hx
    obtain ⟨u,v,_⟩ := ok.2 _ he; grind
  have len := lenMinus nd ok.1 inc
  rw [endSize] at len
  let pick (e : {e // e∈M}) := Classical.choose (ok.2 e.val e.property).2.2.2
  let D := (M.attach.map pick) ++ H
  refine ⟨D,H,?_,(fun _ h=>((memMinus ..).mp h).1),ndMinus nd _,?_,?_⟩
  · intro x hx
    by_cases m : x ∈ ends M
    · obtain ⟨e,he,fe⟩ := used.mp m
      let i : {e // e∈M} := ⟨e,he⟩
      have p := Classical.choose_spec (ok.2 i.val i.property).2.2.2
      change A i.val.1 (pick i) ∧ A i.val.2 (pick i) at p
      refine ⟨pick i, List.mem_append_left _ (List.mem_map_of_mem (List.mem_attach ..)), Or.inr ?_⟩
      change A e.1 (pick i) ∧ A e.2 (pick i) at p
      grind
    · exact ⟨x,List.mem_append_right _ ((memMinus ..).mpr ⟨hx,m⟩),Or.inl rfl⟩
  · simp [D,H,List.length_attach] at *; omega
  · intro x hx y hy xy z ax ay
    obtain ⟨i,j⟩ := (memMinus ..).mp hx
    obtain ⟨i',j'⟩ := (memMinus ..).mp hy
    have larger := mx _ (augOne ok (show G x y from ⟨i,i',xy,z,ax,ay⟩) xy j j')
    simp at larger; omega

private theorem flatCount (N : V → List V) (B H : List V) (d : Nat) (nd : H.Nodup)
    (nodupN : ∀ x∈H, (N x).Nodup) (deg : ∀ x∈H, d ≤ (N x).length)
    (inside : ∀ x∈H, N x ⊆ B)
    (disj : ∀ x∈H, ∀ y∈H, x≠y → ∀ z∈N x, z∉N y) :
    H.length*d ≤ B.length := by
  have aux : (H.flatMap N).Nodup ∧ H.length*d ≤ (H.flatMap N).length := by
    induction H with
    | nil => simp
    | cons a L ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
      obtain ⟨h,l⟩ := ih ht (fun x hx => nodupN x (by simp [hx]))
        (fun x hx => deg x (by simp [hx])) (fun x hx => inside x (by simp [hx]))
        (fun x hx y hy => disj x (by simp [hx]) y (by simp [hy]))
      refine ⟨List.nodup_append.mpr ⟨nodupN a (by simp),h,?_⟩,?_⟩
      · intro z hz z' hz' eq
        obtain ⟨y,hy,yz⟩ := List.mem_flatMap.mp hz'
        exact disj a (by simp) y (by simp [hy]) (by grind) z hz (eq ▸ yz)
      · have := deg a (by simp)
        change (L.length+1)*d ≤ ((N a)++L.flatMap N).length
        rw [List.length_append,Nat.add_mul,Nat.one_mul]; omega
  apply Nat.le_trans aux.2 (aux.1.length_le_of_subset ?_)
  intro z hz
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hz
  exact inside x hx mem
private theorem isolationArithmetic (d t h : Nat) (hd : 2≤d)
    (cap : h*d+2 ≤ 2*d+t) : h≤t+1 ∧ (0<t → h≤t) := by
  cases h with
  | zero => omega
  | succ h =>
    cases h with
    | zero => omega
    | succ h =>
      have hb := Nat.mul_le_mul_left h hd
      change (h+2)*d+2 ≤ 2*d+t at cap
      rw [Nat.add_mul] at cap
      omega

-- The actual radius-one neighborhoods of an edge, no residual hypotheses.
theorem edgeReduction (A : V → V → Prop) (U : List V) (allU : ∀ x, x∈U)
    (nd : U.Nodup) (sym : ∀ x y,A x y→A y x) (irr : ∀ x,¬A x x)
    (tf : ∀ x y z,A x y→ A y z→ ¬A z x)
    (d : Nat) (hd : 2≤d) (mind : ∀ x, d≤(neigh U A x).length)
    (u v : V) (uv : A u v) :
    ∃ D : List V, Dom A D ∧ 2*(D.length+d) ≤ U.length+5 ∧
      (2*d<(neigh U A u).length+(neigh U A v).length →
         2*(D.length+d) ≤ U.length+4) := by
  classical
  let N := neigh U A
  have mn (x : V) : d≤(N x).length := mind x
  have nod (x : V) : (N x).Nodup := nd.sublist List.filter_sublist
  have ne : u≠v := by intro h; subst v; exact irr u uv
  have mem (w x : V) : x∈N w ↔ A w x := by simp [N,memN,allU]
  let T := N u ++ N v
  have nt : T.Nodup := List.nodup_append.mpr ⟨nod u,nod v,by
    intro x hx y hy eq; subst y
    exact tf u v x uv ((mem v x).mp hy) (sym _ _ ((mem u x).mp hx))⟩
  have mt (x : V) : x∈T ↔ A u x ∨ A v x := by simp [T,mem]
  let R := minus U T
  have mr (x : V) : x∈R ↔ ¬A u x ∧ ¬A v x := by simp [R,mt,allU]
  have nr := ndMinus nd T
  have lr : R.length+T.length=U.length := lenMinus nd nt (fun x _=>allU x)
  let Q (x : V) := ∃ y∈R,A x y
  let S := R.filter (fun x=>decide (Q x))
  let I := minus R S
  have nS : S.Nodup := nr.sublist List.filter_sublist
  have nI := ndMinus nr S
  have ms (x : V) : x∈S ↔ x∈R ∧ Q x := by simp [S]
  have mi (x : V) : x∈I ↔ x∈R ∧ ¬Q x := by simp [I,ms]; grind
  have li : I.length+S.length=R.length := lenMinus nr nS (fun x h=>((ms x).mp h).1)
  have live (x : V) (hx : x∈S) : ∃ y∈S, A x y := by
    obtain ⟨xr,y,yr,ay⟩ := (ms x).mp hx
    exact ⟨y,(ms y).mpr ⟨yr,x,xr,sym _ _ ay⟩,ay⟩
  obtain ⟨Ds,domS,sizeS⟩ := half A sym irr S live
  obtain ⟨Di,H,domI,subH,ndH,sizeI,apart⟩ := pairCommon A U I allU nI
  let B := minus T [u,v]
  have nn : [u,v].Nodup := by simp [ne]
  have contain : [u,v] ⊆ T := by
    intro x hx; simp at hx; exact (mt x).mpr (by rcases hx with rfl|rfl <;> grind)
  have lb := lenMinus nt nn contain
  change B.length+2=T.length at lb
  have inside (x : V) (hx : x∈H) : N x ⊆ B := by
    intro z hz
    have axz := (mem x z).mp hz
    obtain ⟨xr,iso⟩ := (mi x).mp (subH hx)
    have ux := (mr x).mp xr
    have zt : z∈T := by
      apply Classical.byContradiction
      intro no
      exact iso ⟨z,(memMinus ..).mpr ⟨allU _,no⟩,axz⟩
    apply (memMinus ..).mpr
    refine ⟨zt,?_⟩
    simp; grind
  have pack := flatCount N B H d ndH (fun x _=>nod x) (fun x _=>mn x) inside
    (fun x hx y hy hn z hz zy=>apart x hx y hy hn z ((mem x z).mp hz) ((mem y z).mp zy))
  let t := T.length-2*d
  have lt : T.length=2*d+t := by
    have et : T.length = (N u).length+(N v).length := List.length_append
    have := mn u; have := mn v; dsimp [t]; omega
  obtain ⟨h1,h2⟩ := isolationArithmetic d t H.length hd (by omega)
  let D := u::v::(Ds++Di)
  refine ⟨D,?_,?_,?_⟩
  · intro x
    by_cases h : x∈T
    · rcases (mt x).mp h with l|r
      · exact ⟨u,by simp [D],Or.inr (sym _ _ l)⟩
      · exact ⟨v,by simp [D],Or.inr (sym _ _ r)⟩
    have xr : x∈R := (memMinus ..).mpr ⟨allU _,h⟩
    by_cases s : x∈S
    · obtain ⟨y,hy,a⟩ := domS x s
      exact ⟨y,by simp [D,hy],a⟩
    · obtain ⟨y,hy,a⟩ := domI x ((memMinus ..).mpr ⟨xr,s⟩)
      exact ⟨y,by simp [D,hy],a⟩
  · simp [D]; omega
  · intro bigger
    have et : T.length = (N u).length+(N v).length := List.length_append
    change 2*d < (N u).length+(N v).length at bigger
    have := h2 (by omega)
    simp [D]; omega

theorem perfectCase (A : V → V → Prop) (U : List V) (allU : ∀ x, x∈U)
    (nd : U.Nodup) (sym : ∀ x y,A x y→A y x) (irr : ∀ x,¬A x x)
    (tf : ∀ x y z,A x y→ A y z→ ¬A z x)
    (d : Nat) (hd : 2≤d) (mind : ∀ x, d≤(neigh U A x).length)
    (size : 3≤U.length) (M : List (Edge V)) (_ok : Mat A M)
    (perfect : U.length=2*M.length) :
    ∃ D : List V, Dom A D ∧ D.length+d≤M.length+2 := by
  obtain ⟨u,hu⟩ : ∃u,u∈U := by
    cases U with
    | nil => simp at size
    | cons a l => exact ⟨a,by simp⟩
  have nz : neigh U A u ≠ [] := by have h:=mind u; intro eq; simp [eq] at h; omega
  obtain ⟨v,hv⟩ : ∃v,v∈neigh U A u := by cases he : neigh U A u <;> simp_all
  obtain ⟨D,dom,h,_⟩ := edgeReduction A U allU nd sym irr tf d hd mind u v (memN.mp hv).2
  exact ⟨D,dom,by omega⟩

theorem nearPerfectNonregular (A : V → V → Prop) (U : List V) (allU : ∀ x, x∈U)
    (nd : U.Nodup) (sym : ∀ x y,A x y→A y x) (irr : ∀ x,¬A x x)
    (tf : ∀ x y z,A x y→ A y z→ ¬A z x)
    (d : Nat) (hd : 2≤d) (mind : ∀ x, d≤(neigh U A x).length)
    (irreg : ∃u,d<(neigh U A u).length)
    (M : List (Edge V)) (_ok : Mat A M) (near : U.length≤2*M.length+1) :
    ∃ D : List V, Dom A D ∧ D.length+d≤M.length+2 := by
  obtain ⟨u,hi⟩ := irreg
  have nz : neigh U A u ≠ [] := by intro eq; simp [eq] at hi
  obtain ⟨v,hv⟩ : ∃v,v∈neigh U A u := by cases he : neigh U A u <;> simp_all
  obtain ⟨D,dom,_,h⟩ := edgeReduction A U allU nd sym irr tf d hd mind u v (memN.mp hv).2
  have vc := mind v
  have := h (by omega)
  exact ⟨D,dom,by omega⟩

#print axioms nearPerfectNonregular
#print axioms edgeReduction
#print axioms perfectCase

-- A counterexample to the near-perfect case must have a 5-cycle through
-- every edge e. We need only rule out 5-step closed walks through e: in a
-- triangle-free loopless graph such a walk is automatically a 5-cycle.
theorem regularEdgeNoFive (A : V → V → Prop) (U : List V) (allU : ∀ x, x∈U)
    (nd : U.Nodup) (sym : ∀ x y,A x y→A y x) (irr : ∀ x,¬A x x)
    (tf : ∀ x y z,A x y→ A y z→ ¬A z x)
    (d : Nat) (reg : ∀ x, (neigh U A x).length=d)
    (u v : V) (uv : A u v)
    (no5 : ¬∃ b w a, A v b ∧ A b w ∧ A w a ∧ A a u) :
    ∃ D : List V, Dom A D ∧ 2*(D.length+d) ≤ U.length+4 := by
  classical
  let N := neigh U A
  have nod (x : V) : (N x).Nodup := nd.sublist List.filter_sublist
  have mem (w x : V) : x∈N w ↔ A w x := by simp [N,memN,allU]
  let T := N u ++ N v
  have nt : T.Nodup := List.nodup_append.mpr ⟨nod u,nod v,by
    intro x hx y hy eq; subst y
    exact tf u v x uv ((mem v x).mp hy) (sym _ _ ((mem u x).mp hx))⟩
  have mt (x : V) : x∈T ↔ A u x ∨ A v x := by simp [T,mem]
  let R := minus U T
  have mr (x : V) : x∈R ↔ ¬A u x ∧ ¬A v x := by simp [R,mt,allU]
  have lr : R.length+T.length=U.length := lenMinus nd nt (fun x _=>allU x)
  have lt : T.length = 2*d := by simp [T,N,reg]; omega
  have live (w : V) (wr : w∈R) : ∃ z∈R, A w z := by
    apply Classical.byContradiction
    intro fail
    have iso (z : V) (az : A w z) : A u z ∨ A v z := by
      by_cases zt : z∈T
      · exact (mt z).mp zt
      · exact False.elim (fail ⟨z,(memMinus ..).mpr ⟨allU _,zt⟩,az⟩)
    have both (i j : V) (ij : A i j) (jw : ¬ A j w) (iw : ¬ A i w)
        (split : ∀ z,A w z → A i z ∨ A j z) : ∃z,A w z ∧ A i z := by
      apply Classical.byContradiction
      intro none
      have small : N w ⊆ minus (N j) [i] := by
        intro z hz
        have wz := (mem w z).mp hz
        rcases split z wz with hit|hit
        · exact False.elim (none ⟨z,wz,hit⟩)
        · exact (memMinus ..).mpr ⟨(mem j z).mpr hit,by simp; grind⟩
      have le := (nod w).length_le_of_subset small
      have l := lenMinus (nod j) (show [i].Nodup by simp)
        (by intro x hx; simp at hx; subst x; exact (mem j i).mpr (sym _ _ ij))
      change (minus (N j) [i]).length+1=(N j).length at l
      have rw' : (N w).length=d := reg w
      have rj' : (N j).length=d := reg j
      omega
    have non := (mr w).mp wr
    obtain ⟨a,wa,ua⟩ := both u v uv non.2 non.1 iso
    obtain ⟨b,wb,vb⟩ := both v u (sym _ _ uv) non.1 non.2 (fun z h => (iso z h).symm)
    exact no5 ⟨b,w,a,vb,sym _ _ wb,wa,sym _ _ ua⟩
  obtain ⟨K,dom,le⟩ := half A sym irr R live
  refine ⟨u::v::K,?_,by simp; omega⟩
  intro x
  by_cases xt : x∈T
  · rcases (mt x).mp xt with h|h
    · exact ⟨u,by simp,Or.inr (sym _ _ h)⟩
    · exact ⟨v,by simp,Or.inr (sym _ _ h)⟩
  · obtain ⟨z,hz,aw⟩ := dom x ((memMinus ..).mpr ⟨allU _,xt⟩)
    exact ⟨z,by simp [hz],aw⟩

#print axioms regularEdgeNoFive
private def bit (p : Bool) : Nat := if p then 1 else 0
private theorem bound5 : ∀ a b c d e : Bool,
    ¬(a=true ∧ b=true) → ¬(b=true ∧ c=true) → ¬(c=true ∧ d=true) →
    ¬(d=true ∧ e=true) → ¬(e=true ∧ a=true) →
    bit a+bit b+bit c+bit d+bit e ≤ 2 := by decide

theorem cycleIncidence (A : V → V → Prop)
    (sym : ∀ x y,A x y→A y x) (tf : ∀ x y z,A x y→ A y z→ ¬A z x)
    (a b c d e : V) (ab : A a b) (bc : A b c) (cd : A c d) (de : A d e) (ea : A e a)
    (U : List V) :
    (neigh U A a).length + (neigh U A b).length + (neigh U A c).length +
    (neigh U A d).length + (neigh U A e).length ≤ 2*U.length := by
  classical
  have forbid (i j w : V) (ij : A i j) : ¬(decide (A i w) = true ∧ decide (A j w)=true) := by
    intro ⟨iw,jw⟩
    exact tf i j w ij (of_decide_eq_true jw) (sym _ _ (of_decide_eq_true iw))
  have add (x w : V) (L : List V) : (neigh (w::L) A x).length =
      bit (decide (A x w))+(neigh L A x).length := by
    by_cases p : A x w <;> simp [neigh,bit,p,Nat.add_comm]
  induction U with
  | nil => simp [neigh]
  | cons w U ih =>
    have h := bound5 _ _ _ _ _ (forbid _ _ w ab) (forbid _ _ w bc)
      (forbid _ _ w cd) (forbid _ _ w de) (forbid _ _ w ea)
    simp only [add,List.length_cons]
    omega

-- G has a near-perfect matching but fails the required bound. Thus every
-- edge is on a pentagon, G is regular, and 5d ≤ 2n: three consequences,
-- none assumed. This isolates the numerically tight remaining case.
theorem nearPerfectReduction (A : V → V → Prop) (U : List V) (allU : ∀ x,x∈U)
    (nd : U.Nodup) (sym : ∀ x y,A x y→A y x) (irr : ∀ x,¬A x x)
    (tf : ∀ x y z,A x y→ A y z→ ¬A z x)
    (d : Nat) (hd : 2≤d) (mind : ∀ x,d≤(neigh U A x).length)
    (size : 3≤U.length) (M : List (Edge V)) (ok : Mat A M)
    (near : U.length≤2*M.length+1)
    (bad : ¬∃D : List V, Dom A D ∧ D.length+d≤M.length+2) :
    (∀x,(neigh U A x).length=d) ∧
    (∀u v,A u v→∃b w a,A v b ∧ A b w ∧ A w a ∧ A a u) ∧
    U.length=2*M.length+1 ∧ 5*d≤2*U.length := by
  classical
  have reg (x : V) : (neigh U A x).length=d := by
    have h := mind x
    by_cases ok' : (neigh U A x).length=d
    · exact ok'
    · exact False.elim (bad (nearPerfectNonregular A U allU nd sym irr tf d hd mind
        ⟨x,by omega⟩ M ok near))
  have penta (u v : V) (uv : A u v) : ∃ b w a, A v b ∧ A b w ∧ A w a ∧ A a u := by
    apply Classical.byContradiction
    intro no
    obtain ⟨D,dom,le⟩ := regularEdgeNoFive A U allU nd sym irr tf d reg u v uv no
    exact bad ⟨D,dom,by omega⟩
  have cap := ok.1.length_le_of_subset (l₂:=U) (fun x _=>allU x)
  rw [endSize] at cap
  have odd : U.length=2*M.length+1 := by
    by_cases perfect : U.length=2*M.length
    · exact False.elim (bad (perfectCase A U allU nd sym irr tf d hd mind size M ok perfect))
    · omega
  obtain ⟨u,_⟩ : ∃u,u∈U := by
    cases U with
    | nil => simp at size
    | cons a l => exact ⟨a,by simp⟩
  have nz : neigh U A u ≠ [] := by have h := mind u; intro eq; simp [eq] at h; omega
  obtain ⟨v,hv⟩ : ∃v,v∈neigh U A u := by cases he : neigh U A u <;> simp_all
  have uv := (memN.mp hv).2
  obtain ⟨b,w,a,vb,bw,wa,au⟩ := penta u v uv
  have den := cycleIncidence A sym tf u v b w a uv vb bw wa au U
  simp only [reg] at den
  exact ⟨reg,penta,odd,by omega⟩

#print axioms cycleIncidence
#print axioms nearPerfectReduction

-- Weighted finite averaging, entirely in Nat. At each vertex there is
-- one way to include it and q ways to leave it out.
private def avg (q : Nat) (U : List V) (f : List V → Nat) : Nat :=
  match U with
  | [] => f []
  | a::L => q*avg q L f + avg q L (fun D => f (a::D))

private theorem avgEq (q : Nat) (U : List V) (f g : List V → Nat)
    (eq : ∀D, f D=g D) : avg q U f=avg q U g := by
  have e : f=g := funext eq
  rw [e]
private theorem avgCon (q : Nat) (U : List V) (k : Nat) :
    avg q U (fun _=>k)=(q+1)^U.length*k := by
  induction U with
  | nil => simp [avg]
  | cons a L ih =>
    simp only [avg,ih,List.length_cons,Nat.pow_succ]
    grind
private theorem avgAdd (q : Nat) (U : List V) (f g : List V → Nat) :
    avg q U (fun D=>f D+g D)=avg q U f+avg q U g := by
  induction U generalizing f g with
  | nil => rfl
  | cons a L ih =>
    simp only [avg,ih]
    rw [← ih (fun D=>f (a::D)) (fun D=>g (a::D))]
    grind
private theorem avgMul (q k : Nat) (U : List V) (f : List V → Nat) :
    avg q U (fun D=>k*f D)=k*avg q U f := by
  induction U generalizing f with
  | nil => rfl
  | cons a L ih => simp only [avg,ih]; grind
private theorem avgLow (q : Nat) (L : List V) (f : List V → Nat) (b : Nat)
    (h : ∀D,b≤f D) : (q+1)^L.length*b≤avg q L f := by
  induction L generalizing f with
  | nil => simpa [avg] using h []
  | cons a L ih =>
    have x := Nat.mul_le_mul_left q (ih f h)
    have y := ih (fun D=>f (a::D)) (fun D=>h (a::D))
    have := Nat.add_le_add x y
    rw [List.length_cons,Nat.pow_succ]
    simp only [avg]
    grind
private theorem avgLen (q : Nat) (L : List V) :
    (q+1)*avg q L List.length=L.length*(q+1)^L.length := by
  induction L with
  | nil => simp [avg]
  | cons a L ih =>
    simp only [avg,List.length_cons,Nat.pow_succ]
    rw [avgAdd q L List.length (fun _=>1),avgCon]
    grind

private def misses (P : V → Bool) (D : List V) := D.all (fun x=> !(P x))
private theorem avgMiss (q : Nat) (L : List V) (P : V → Bool) :
    avg q L (fun D=>if misses P D then 1 else 0)=
    q^(L.filter P).length * (q+1)^(L.filter (fun x=> !(P x))).length := by
  induction L with
  | nil => simp [avg,misses]
  | cons a L ih =>
    rw [avg,ih]
    cases h : P a with
    | false =>
      have e (D : List V) : misses P (a::D)=misses P D := by simp [misses,h]
      simp only [e,ih]
      simp [h,Nat.pow_succ]; grind
    | true =>
      have e (D : List V) : misses P (a::D)=false := by simp [misses,h]
      simp [e,avgCon,h,Nat.pow_succ]; grind

private def closed (A : V → V → Prop) (x z : V) : Bool := by
  classical exact decide (x=z ∨ A x z)

private def uncovered (A : V → V → Prop) (U D : List V) :=
  U.filter (fun x=>misses (closed A x) D)
private theorem repair (A : V → V → Prop) (U : List V) (allU : ∀x,x∈U) (D : List V) :
    Dom A (D++uncovered A U D) := by
  classical
  intro x
  by_cases yes : ∃z∈D,x=z ∨ A x z
  · obtain ⟨z,hz,az⟩ := yes
    exact ⟨z,List.mem_append_left _ hz,az⟩
  · refine ⟨x,List.mem_append_right _ (List.mem_filter.mpr ⟨allU _,?_⟩),Or.inl rfl⟩
    simp [misses,closed,List.all_eq_true] at *
    grind

private theorem avgMissMany (A : V → V → Prop) (q w : Nat) (S T : List V)
    (same : ∀x∈T, avg q S (fun D=>if misses (closed A x) D then 1 else 0)=w) :
    avg q S (fun D=> (uncovered A T D).length)=T.length*w := by
  induction T with
  | nil => simp [uncovered,avgCon]
  | cons a T ih =>
    have ha := same a (by simp)
    have ht := ih (fun x hx=>same x (by simp [hx]))
    have h (D : List V) : (uncovered A (a::T) D).length =
      (if misses (closed A a) D then 1 else 0)+(uncovered A T D).length := by
      cases e : misses (closed A a) D <;> simp [uncovered,e,Nat.add_comm]
    rw [avgEq q S _ _ h,avgAdd,ha,ht]
    simp [Nat.add_mul,Nat.add_comm]

theorem alteration (A : V → V → Prop) (U : List V) (allU : ∀x,x∈U)
    (q d : Nat) (reg : ∀x, (U.filter (closed A x)).length=d+1)
    (n : 0<U.length) :
    ∃ D : List V, Dom A D ∧ (q+1)^(d+1)*D.length ≤
      U.length*((q+1)^d+q^(d+1)) := by
  classical
  obtain ⟨a,_⟩ : ∃a,a∈U := by
    cases U with
    | nil => simp at n
    | cons b l => exact ⟨b,by simp⟩
  have cap := List.length_filter_le (closed A a) U
  rw [reg] at cap
  let t := U.length-(d+1)
  have len : U.length=t+(d+1) := by dsimp [t]; omega
  have same (x : V) (_ : x∈U) : avg q U (fun D=>if misses (closed A x) D then 1 else 0)=
        q^(d+1)*(q+1)^t := by
    rw [avgMiss,reg]
    have h := splitFilter U (closed A x)
    rw [reg] at h
    congr 2; omega
  have hm := avgMissMany A q _ U U same
  let f (D : List V) := D.length+(uncovered A U D).length
  have hf : avg q U f = avg q U List.length+ U.length*(q^(d+1)*(q+1)^t) := by
    rw [←hm]; exact avgAdd q U _ _
  have hl := avgLen q U
  let k := (q+1)^(d+1)
  let B := U.length*((q+1)^d+q^(d+1))
  have av : k*avg q U f ≤ (q+1)^U.length*B := by
    rw [hf]
    have qw : (q+1)^U.length=(q+1)^t*k := by rw [len,Nat.pow_add]
    have kk : k=(q+1)^d*(q+1) := Nat.pow_succ ..
    dsimp [B]
    -- substitute only the needed product; avoid expanding arbitrary exponents.
    calc
      k*(avg q U List.length+U.length*(q^(d+1)*(q+1)^t))
          = (q+1)^d*((q+1)*avg q U List.length)+k*(U.length*(q^(d+1)*(q+1)^t)) := by rw [kk]; grind
      _ = (q+1)^d*(U.length*(q+1)^U.length)+k*(U.length*(q^(d+1)*(q+1)^t)) := by rw [hl]
      _ = (q+1)^U.length*(U.length*((q+1)^d+q^(d+1))) := by rw [qw]; grind
      _ ≤ _ := Nat.le_refl _
  by_cases good : ∃D, k*f D≤B
  · obtain ⟨D,hd⟩ := good
    exact ⟨_,repair A U allU D,by simpa [f] using hd⟩
  · have bad (D : List V) : B+1≤k*f D := by
      by_cases h : k*f D≤B
      · exact False.elim (good ⟨D,h⟩)
      · omega
    have hb := avgLow q U _ _ bad
    rw [avgMul,Nat.mul_add,Nat.mul_one] at hb
    have pos : 0<(q+1)^U.length := Nat.pow_pos (by omega)
    omega

#print axioms alteration
private def totalDeg (A : V → V → Prop) (S T : List V) : Nat :=
  ((T.map (fun x=>(neigh S A x).length))).sum
private theorem sumDegCon (A : V → V → Prop) (S T : List V) (d : Nat)
    (reg : ∀ x∈T,(neigh S A x).length=d) : totalDeg A S T=T.length*d := by
  induction T with
  | nil => simp [totalDeg]
  | cons a L ih =>
    have := ih (fun x hx=>reg x (by simp [hx]))
    simp [totalDeg] at *
    rw [this,reg.1]
    grind
private theorem hand (A : V → V → Prop) (sym : ∀ u v,A u v→A v u) (irr : ∀x,¬A x x)
    (S : List V) : totalDeg A S S % 2 = 0 := by
  classical
  have ins (u : V) (L T : List V) :
      totalDeg A (u::L) T=totalDeg A L T+(neigh T A u).length := by
    induction T with
    | nil => simp [totalDeg,neigh]
    | cons a T ih =>
      have sy : A a u ↔ A u a := ⟨sym _ _,sym _ _⟩
      by_cases adj : A u a <;> simp [totalDeg,neigh,sy,adj] at * <;> omega
  induction S with
  | nil => rfl
  | cons a L ih =>
    change ( (neigh (a::L) A a).length + totalDeg A (a::L) L) % 2=0
    rw [ins]
    simp [neigh,irr] at *
    omega

private theorem closedSize (A : V→V→Prop) (U : List V) (nd : U.Nodup)
    (au : ∀x,x∈U) (irr : ∀x,¬ A x x) (x : V) :
    (U.filter (closed A x)).length=(neigh U A x).length+1 := by
  classical
  let C := U.filter (closed A x)
  have mc (z:V) : z∈C ↔ x=z ∨ A x z := by simp [C,closed,au]
  let L := x::neigh U A x
  have ml (z:V) : z∈L ↔ x=z ∨ A x z := by simp [L,memN,au,eq_comm]
  have nl : L.Nodup := List.nodup_cons.mpr ⟨by simp [memN,irr],nd.sublist List.filter_sublist⟩
  have nc : C.Nodup := nd.sublist List.filter_sublist
  exact Nat.le_antisymm (nc.length_le_of_subset (l₂:=L) (fun z h=>(ml z).mpr ((mc z).mp h)))
    (nl.length_le_of_subset (l₂:=C) (fun z h=>(mc z).mpr ((ml z).mp h)))

private theorem ratioLift (q a b lo : Nat)
    (init : a*((q+1)^lo+q^(lo+1))≤b*(q+1)^(lo+1))
    (d : Nat) (h : lo≤d) : a*((q+1)^d+q^(d+1))≤b*(q+1)^(d+1) := by
  induction d with
  | zero =>
    have hh : lo=0 := by omega
    simpa [hh] using init
  | succ m ih =>
    by_cases low : lo≤m
    · have mult := Nat.mul_le_mul_right (q+1) (ih low)
      calc
        a*((q+1)^(m+1)+q^((m+1)+1))
            ≤ (a*((q+1)^m+q^(m+1)))*(q+1) := by rw [Nat.pow_succ q (m+1),Nat.pow_succ (q+1) m]; grind
        _ ≤ (b*(q+1)^(m+1))*(q+1) := mult
        _ = _ := by rw [Nat.pow_succ (q+1) (m+1)]; grind
    · have eq : lo=m+1 := by omega
      simpa [eq] using init

private theorem boundByRatio (A : V→V→Prop) (U : List V) (allU : ∀x,x∈U)
    (d q a b : Nat) (reg : ∀x,(U.filter (closed A x)).length=d+1) (n:0<U.length)
    (ratio : a*((q+1)^d+q^(d+1))≤b*(q+1)^(d+1)) :
    ∃D, Dom A D ∧ a*D.length≤b*U.length := by
  obtain ⟨D,dom,ineq⟩ := alteration A U allU q d reg n
  let k := (q+1)^(d+1)
  have kpos : 0<k := Nat.pow_pos (by omega)
  have eqn := Nat.mul_le_mul_left a ineq
  have rat := Nat.mul_le_mul_left U.length ratio
  refine ⟨D,dom,?_⟩
  refine Nat.le_of_mul_le_mul_left ?_ kpos
  change k*(a*D.length)≤k*(b*U.length)
  change k*D.length ≤ _ at ineq
  change _ ≤ b*k at ratio
  change a*(k*D.length) ≤ _ at eqn
  change _ ≤ U.length*(b*k) at rat
  grind

-- A hypothetical counterexample WITH a near-perfect matching is now in a
-- concrete finite (order, degree) rectangle, but its remaining graph cases
-- are not decided by this theorem.
theorem finiteNearPerfect (A : V → V → Prop) (U : List V) (allU : ∀x,x∈U)
    (nd : U.Nodup) (sym : ∀ x y,A x y→A y x) (irr : ∀ x,¬A x x)
    (tf : ∀ x y z,A x y→ A y z→ ¬A z x)
    (d : Nat) (hd : 2≤d) (mind : ∀ x,d≤(neigh U A x).length)
    (size : 3≤U.length) (M : List (Edge V)) (ok : Mat A M)
    (near : U.length≤2*M.length+1)
    (bad : ¬∃D : List V, Dom A D ∧ D.length+d≤M.length+2) :
    d%2=0 ∧ 4≤d ∧ d<64 ∧ 5*d≤2*U.length ∧ U.length=2*M.length+1 ∧
    (if d≤6 then U.length<80*d else U.length<8*d) := by
  obtain ⟨reg,_,odd,den⟩ := nearPerfectReduction A U allU nd sym irr tf d hd mind size M ok near bad
  have hp := hand A sym irr U
  rw [sumDegCon A U U d (fun x _=>reg x),Nat.mul_mod,odd] at hp
  have eo : (2*M.length+1)%2=1 := by omega
  rw [eo,Nat.one_mul,Nat.mod_mod] at hp
  have parity : d%2=0 := hp
  have big : 4≤d := by
    by_cases sm : d≤2
    · have alive (x : V) : ∃ y,A x y := by
        have nz : neigh U A x ≠ [] := by have h := mind x; intro e; simp [e] at h; omega
        obtain ⟨y,hy⟩ : ∃y,y∈neigh U A x := by cases e : neigh U A x <;> simp_all
        exact ⟨y,(memN.mp hy).2⟩
      obtain ⟨D,M',dom,ok',sz⟩ := one_per_edge A sym irr alive U allU
      have c := ok'.1.length_le_of_subset (l₂:=U) (fun z _=>allU z)
      rw [endSize] at c
      exact False.elim (bad ⟨D,dom,by omega⟩)
    · omega
  have cReg (x : V) : (U.filter (closed A x)).length=d+1 := by rw [closedSize A U nd allU irr,reg]
  have pos : 0<U.length := by omega
  have cutoff : d<64 := by
    by_cases h : 64≤d
    · obtain ⟨D,dom,le⟩ := boundByRatio A U allU d 15 10 1 cReg pos (ratioLift 15 10 1 64 (by decide) d h)
      exact False.elim (bad ⟨D,dom,by omega⟩)
    · omega
  refine ⟨parity,big,cutoff,den,odd,?_⟩
  split
  next lo =>
    obtain ⟨D,dom,le⟩ := boundByRatio A U allU d 3 80 39 cReg pos (ratioLift 3 80 39 4 (by decide) d big)
    by_cases h : U.length<80*d
    · exact h
    · exact False.elim (bad ⟨D,dom,by omega⟩)
  next hi =>
    obtain ⟨D,dom,le⟩ := boundByRatio A U allU d 3 8 3 cReg pos (ratioLift 3 8 3 8 (by decide) d (by omega))
    by_cases h : U.length<8*d
    · exact h
    · exact False.elim (bad ⟨D,dom,by omega⟩)

#print axioms finiteNearPerfect

private def wt (f : V→Nat) (U : List V) := (U.map f).sum
private theorem wtAdd (f g : V→Nat) (L:List V) :
    wt (fun x=>f x+g x) L=wt f L+wt g L := by
  induction L with
  | nil=>rfl
  | cons a L h=>simp [wt] at *; omega
private theorem wtCon (L : List V) (k:Nat) : wt (fun _=>k) L=L.length*k := by
  induction L with
  | nil => simp [wt]
  | cons a L h=>simp [wt] at *; grind
private theorem wtLe (f g : V→Nat) (L : List V) (mord : ∀x∈L,f x≤g x) :
    wt f L≤wt g L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    exact Nat.add_le_add (mord a (by simp)) (ih (fun x hx=>mord x (by simp [hx])))
private theorem wtSwap (X Y : List V) (f : V→V→Nat) :
    wt (fun x=>wt (f x) Y) X=wt (fun y=>wt (fun x=>f x y) X) Y := by
  induction X with
  | nil => simp [wt,List.map_const']
  | cons a L ih =>
    change wt (f a) Y+wt (fun x=>wt (f x) Y) L=wt (fun y=>f a y + wt (fun x=>f x y) L) Y
    rw [wtAdd,ih]
private theorem wtBool (L : List V) (F : V→Bool) :
    wt (fun x=>bit (F x)) L=(L.filter F).length := by
  induction L with
  | nil=>rfl
  | cons a L ih=> cases h : F a <;> simp [wt,bit,h] at * <;> omega

def advance (s : Nat) : Nat→Nat→Nat→Nat
  | 0,_,r=>r
  | k+1,y,r=>if r=0 then 0 else advance s k (y-1) (r*(y-s)/y)

-- Greedy uncovered counts in the actual graph, not just numeric inequalities.
private theorem greedyReal (A : V→V→Bool) (s : Nat) (positive : 0<s)
    (k : Nat) (X Y : List V) (nd : Y.Nodup) (w : Nat) (start : X.length≤w)
    (rows : ∀x∈X,(Y.filter (A x)).length=s)
    (win : advance s k Y.length w=0) :
    ∃D : List V, D.length≤k ∧ ∀x∈X, ∃z∈D,A x z=true := by
  classical
  induction k generalizing X Y w with
  | zero =>
    simp [advance] at win
    have h : X=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],by simp,by simp [h]⟩
  | succ k ih =>
    by_cases emp : X=[]
    · exact ⟨[],by simp,by simp [emp]⟩
    obtain ⟨x,hx⟩ : ∃x,x∈X := by cases X with
      | nil => contradiction
      | cons b l => exact ⟨b,by simp⟩
    have cap := List.length_filter_le (A x) Y
    rw [rows x hx] at cap
    have pos : 0<Y.length := by omega
    let r' := w*(Y.length-s)/Y.length
    let rem (z : V) := X.filter (fun x=> !(A x z))
    have mcol (z : V) : wt (fun x=>bit (!(A x z))) X=(rem z).length := wtBool X _
    have bound : ∃z∈Y, (rem z).length≤r' := by
      apply Classical.byContradiction
      intro none
      have each (z : V) (hz : z∈Y) : r'+1 ≤ (rem z).length := by
        by_cases good : (rem z).length≤r'
        · exact False.elim (none ⟨z,hz,good⟩)
        · omega
      let f (x z : V) := bit (!(A x z))
      have row (x : V) (hx : x∈X) : wt (f x) Y=Y.length-s := by
        have l:=splitFilter Y (A x)
        rw [rows x hx] at l
        change wt (fun z=>bit (!(A x z))) Y=_
        rw [wtBool]; omega
      have lo := wtLe (fun _=>r'+1) (fun z=>wt (fun x=>f x z) X) Y
        (fun z hz=>by rw [mcol]; exact each z hz)
      have hi := wtLe (fun x=>wt (f x) Y) (fun _=>Y.length-s) X
        (fun x hx=>Nat.le_of_eq (row x hx))
      rw [←wtSwap X Y f,wtCon] at lo
      rw [wtCon] at hi
      have mul := Nat.mul_le_mul_right (Y.length-s) start
      have lt : w*(Y.length-s) < (r'+1)*Y.length :=
        (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
      rw [Nat.mul_comm (r'+1) Y.length] at lt
      omega
    obtain ⟨z,hz,shr⟩ := bound
    let Z := minus Y [z]
    have ysize : Z.length+1=Y.length := lenMinus nd (by simp)
      (show [z]⊆Y by intro t ht; simp at ht; simpa [ht] using hz)
    have eqz : Z.length=Y.length-1 := by omega
    have keep (x : V) (hx : x∈rem z) : (Z.filter (A x)).length=s := by
      obtain ⟨hX,notz⟩ := List.mem_filter.mp hx
      have no : A x z = false := by simpa using notz
      have eq : Z.filter (A x)=Y.filter (A x) := by
        dsimp [Z,minus]
        rw [List.filter_filter]
        apply List.filter_congr
        intro y hy
        by_cases v : y=z
        · subst y; simp [no]
        · simp [v]
      rw [eq,rows x hX]
    have wp : w≠0 := by have : 0<X.length := List.length_pos_iff.mpr emp; omega
    have next : advance s k Z.length r'=0 := by simpa only [eqz,r',advance,wp,ite_false] using win
    obtain ⟨D,sz,dom⟩ := ih (rem z) Z (ndMinus nd _) r' shr keep next
    refine ⟨z::D,by simp; omega,?_⟩
    intro x hx
    by_cases cov : A x z=true
    · exact ⟨z,by simp,cov⟩
    · have xr : x ∈ rem z := by simp [rem,hx,cov]
      obtain ⟨y,hy,h⟩ := dom x xr
      exact ⟨y,by simp [hy],h⟩
private theorem beginGreedy (A : V→V→Prop) (U C X : List V) (au : ∀x,x∈U)
    (nd : U.Nodup) (cn : C.Nodup) (s k : Nat) (spos : 0<s)
    (reg : ∀x,(U.filter (closed A x)).length=s)
    (mx : ∀x,x∈X ↔ ¬∃z∈C,x=z ∨ A x z)
    (win : advance s k (U.length-C.length) X.length=0) :
    ∃ D : List V, Dom A D ∧ D.length≤C.length+k := by
  classical
  let Y := minus U C
  have ys := lenMinus nd cn (fun z _=>au z)
  have yl : Y.length=U.length-C.length := by dsimp [Y];omega
  have row (x : V) (hx:x∈X) : (Y.filter (closed A x)).length=s := by
    have no := (mx x).mp hx
    have eq : Y.filter (closed A x)=U.filter (closed A x) := by
      dsimp [Y,minus]
      rw [List.filter_filter]
      apply List.filter_congr
      intro z hz
      by_cases mem : z∈C
      · have bad : ¬(x=z ∨ A x z) := fun p=>no ⟨z,mem,p⟩
        simp [closed,mem,bad]
      · simp [mem]
    rw [eq,reg]
  obtain ⟨D,le,dom⟩ := greedyReal (closed A) s spos k X Y (ndMinus nd C) X.length
    (Nat.le_refl _) row (by simpa only [yl] using win)
  refine ⟨C++D,?_,by simp; omega⟩
  intro x
  by_cases old : ∃z∈C,x=z ∨ A x z
  · obtain ⟨z,hz,a⟩ := old
    exact ⟨z,List.mem_append_left _ hz,a⟩
  · obtain ⟨z,hz,a⟩ := dom x ((mx x).mpr old)
    exact ⟨z,List.mem_append_right _ hz,of_decide_eq_true a⟩

private def leftovers : List (Nat × Nat) :=
  [(11,4),(13,4),(15,6),(17,6),(19,6),(21,8),(23,8),(25,10)]
private abbrev numOK (n d : Nat) : Prop :=
  5*d≤2*n → n<(if d≤6 then 80 else 8)*d →
  advance (d+1) (n/2-d) (n-2) (n-2*d) ≠ 0 →
  advance (d+1) (n/2-d+2) n n ≠ 0 → (n,d)∈leftovers

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem tableOK : ∀ i : Fin 30, ∀ j : Fin 250, numOK (2*j.val+1) (2*i.val+4) := by decide +kernel

theorem eightNearPerfect (A : V→V→Prop) (U:List V) (au:∀x,x∈U)
    (nd : U.Nodup) (sym : ∀x y,A x y→A y x) (irr:∀x,¬A x x)
    (tf : ∀x y z,A x y→A y z→¬A z x)
    (d:Nat) (hd : 2≤d) (mind:∀x,d≤(neigh U A x).length) (size:3≤U.length)
    (M : List (Edge V)) (ok:Mat A M) (near:U.length≤2*M.length+1)
    (bad : ¬∃D : List V, Dom A D ∧ D.length+d≤M.length+2) :
    (U.length,d) ∈ [(11,4),(13,4),(15,6),(17,6),(19,6),(21,8),(23,8),(25,10)] := by
  classical
  obtain ⟨par,lb,hb,den,odd,bnd⟩ := finiteNearPerfect A U au nd sym irr tf d hd mind size M ok near bad
  obtain ⟨reg,_,_,_⟩ := nearPerfectReduction A U au nd sym irr tf d hd mind size M ok near bad
  have rr (x:V) : (U.filter (closed A x)).length=d+1 := by rw [closedSize A U nd au irr,reg]
  have hi : (d-4)/2<30 := by omega
  have hj : U.length/2<250 := by split at bnd <;>omega
  have cert:=tableOK ⟨_,hi⟩ ⟨_,hj⟩
  change numOK (2*(U.length/2)+1) (2*((d-4)/2)+4) at cert
  rw [show 2*(U.length/2)+1=U.length by omega,show 2*((d-4)/2)+4=d by omega] at cert
  apply cert den (by split at bnd <;> split <;> omega)
  · intro pass
    obtain ⟨u,_⟩ : ∃u,u∈U := by
      cases U with
      | nil=>simp at size
      | cons a l=>exact ⟨a,by simp⟩
    have nz : neigh U A u≠[] := by intro eq;have h:=reg u;rw [eq] at h;simp at h;omega
    obtain ⟨v,hv⟩ : ∃v,v∈neigh U A u := by cases e:neigh U A u <;>simp_all
    have uv: A u v := (memN.mp hv).2
    let T := neigh U A u ++ neigh U A v
    have ne:u≠v := by intro e;subst v;exact irr u uv
    have tn:T.Nodup := List.nodup_append.mpr ⟨nd.sublist List.filter_sublist,nd.sublist List.filter_sublist,by
      intro x hx y hy eq;subst y;exact tf u v x uv (memN.mp hy).2 (sym _ _ (memN.mp hx).2)⟩
    have len := lenMinus nd tn (fun x _=>au x)
    have ts:T.length=2*d := by simp [T,reg];omega
    let X:=minus U T
    have xl:X.length=U.length-2*d := by dsimp [X];omega
    have mx (x:V): x∈X ↔ ¬∃z∈[u,v],x=z ∨ A x z := by
      simp [X,T,memN,au]; grind
    obtain ⟨D,dom,le⟩ := beginGreedy A U [u,v] X au nd (by simp [ne]) (d+1)
      (U.length/2-d) (by omega) rr mx (by simpa only [xl,List.length_cons,List.length_nil] using pass)
    simp only [List.length_cons,List.length_nil] at le
    exact bad ⟨D,dom,by omega⟩
  · intro pass
    obtain ⟨D,dom,le⟩ := beginGreedy A U [] U au nd (by simp) (d+1)
      (U.length/2-d+2) (by omega) rr (by simp [au]) (by simpa using pass)
    simp at le
    exact bad ⟨D,dom,by omega⟩

#print axioms eightNearPerfect

private abbrev Label := Fin 5
private def cir : List Label := [0,1,2,3,4]
private def nxt (i:Label) : Label := ⟨(i.val+1)%5,by omega⟩
private abbrev ring (i j:Label) := j=nxt i ∨ i=nxt j
private def palette (k : Nat) (i:Label) :=
  cir.filter (fun j=> if k=3 then j != i && j != nxt i else if k=4 then j != i else true)
private theorem pal3 : ∀a b:Label, ∃i:Label,a∈palette 3 i ∧ b∈palette 3 i := by decide
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pal4 : ∀a b c d:Label, ∃i:Label,a∈palette 4 i ∧ b∈palette 4 i ∧
      c∈palette 4 i ∧ d∈palette 4 i := by decide
private theorem pall : ∀i:Label,i∈cir := by decide
private theorem pn : ∀i:Label,(palette 3 i).length=3 ∧ (palette 4 i).length=4 := by decide
private theorem ptrans : ∀i j t:Label, i≠j → ¬ring i j →
    (i∈palette 3 t ∨ j∈palette 3 t) ∧ (i∈palette 4 t ∨ j∈palette 4 t) := by decide
private theorem trip : ∀i j k:Label, i≠j → j≠k → i≠k →
    ring i j ∨ ring j k ∨ ring i k := by decide

private def palCost (m:Nat) := if m≤2 then 3 else if m≤4 then 4 else 5
private def pod (P I : List Label) := (∀i∈I,i∈P) ∧
  ∀i j:Label,i≠j→¬ring i j→i∈P ∨ j∈P
private theorem pickPal (I:List Label) : ∃P, pod P I ∧ P.length≤palCost I.length := by
  let th3 (I:List Label) (a b:Label) (sub : ∀i∈I,i=a∨i=b) (le : I.length≤2) :
      ∃P,pod P I ∧ P.length≤palCost I.length := by
    obtain ⟨t,ha,hb⟩ := pal3 a b
    exact ⟨palette 3 t,⟨fun i hi=>by rcases sub i hi with rfl|rfl <;> assumption,
      fun i j ne ed=>(ptrans i j t ne ed).1⟩,by simp [pn,palCost,le]⟩
  let th4 (I:List Label) (a b c d:Label) (sub : ∀i∈I,i=a∨i=b∨i=c∨i=d) (l:I.length>2) (h:I.length≤4) :
      ∃P,pod P I ∧ P.length≤palCost I.length := by
    obtain ⟨t,ha,hb,hc,hd⟩ := pal4 a b c d
    exact ⟨palette 4 t,⟨fun i hi=>by rcases sub i hi with rfl|rfl|rfl|rfl <;> assumption,
      fun i j ne ed=>(ptrans i j t ne ed).2⟩,by simp [pn,palCost,h,show ¬I.length≤2 by omega]⟩
  match I with
  | []=>exact th3 _ 0 0 (by simp) (by simp)
  | [a]=>exact th3 _ a a (by simp) (by simp)
  | [a,b]=>exact th3 _ a b (by simp) (by simp)
  | [a,b,c]=>exact th4 _ a b c c (by simp) (by simp) (by simp)
  | [a,b,c,d]=>exact th4 _ a b c d (by simp) (by simp) (by simp)
  | a::b::c::d::e::xs=>
    exact ⟨cir,⟨fun i _=>pall i,fun i _ _ _=>Or.inl (pall i)⟩,by simp [palCost,cir]⟩

private theorem wCross {W : Type} (X : List V) (Y : List W) (f : V→W→Nat) :
    wt (fun x=>wt (f x) Y) X=wt (fun y=>wt (fun x=>f x y) X) Y := by
  induction X with
  | nil=>simp [wt,List.map_const']
  | cons a L ih=>
    change wt (f a) Y+wt (fun x=>wt (f x) Y) L=wt (fun y=>f a y+wt (fun x=>f x y) L) Y
    rw [wtAdd,ih]
private theorem wCong (L:List V) (f g:V→Nat) (eq:∀x∈L,f x=g x) : wt f L=wt g L :=
  Nat.le_antisymm (wtLe _ _ _ (fun x h=>Nat.le_of_eq (eq x h))) (wtLe _ _ _ (fun x h=>Nat.le_of_eq (eq x h).symm))

private theorem c5Cover (A : V→V→Prop) (U : List V) (univ:∀x,x∈U) (nd:U.Nodup)
    (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x) (tf:∀x y z,A x y→A y z→¬A z x)
    (d:Nat) (reg:∀x,(neigh U A x).length=d)
    (c:Label→V) (inj : ∀i j,c i=c j→i=j) (cy:∀i,A (c i) (c (nxt i))) :
    ∃(z s:Nat), 2*z+s+5*d=2*U.length ∧ ∀k,
      advance (d+1) k (U.length-5) z=0 →
      ∃D:List V,Dom A D ∧ D.length≤palCost s+k := by
  classical
  let bb (x:V) (i:Label) : Bool := decide (A x (c i))
  let L (x:V) := cir.filter (bb x)
  have ml (x:V) (i:Label) : i∈L x ↔ A x (c i) := by simp [L,bb,pall]
  have nL (x:V) : (L x).Nodup := List.Nodup.sublist List.filter_sublist (by decide : cir.Nodup)
  have nonadj (x:V) (a b:Label) (ha:a∈L x) (hb:b∈L x) : ¬ring a b := by
    intro h; have av := (ml x a).mp ha; have bv := (ml x b).mp hb
    rcases h with rfl|rfl
    · exact tf x _ _ av (cy _) (sym _ _ bv)
    · exact tf x _ _ bv (cy _) (sym _ _ av)
  have small (x:V) : (L x).length≤2 := by
    generalize eq : L x=l
    match l with
    | [] => decide
    | [_]=>simp
    | [_,_]=>simp
    | a::b::e::xs=>
      have no := nL x; rw [eq] at no; simp [List.nodup_cons] at no
      have ma : a∈L x := by simp [eq]
      have mb : b∈L x := by simp [eq]
      have me : e∈L x := by simp [eq]
      have bad := trip a b e (by grind) (by grind) (by grind)
      rcases bad with h|h|h <;> first | exact False.elim (nonadj x a b ma mb h) | exact False.elim (nonadj x b e mb me h) | exact False.elim (nonadj x a e ma me h)
  let Z:=U.filter (fun x=> (L x).length==0)
  let S:=U.filter (fun x=> (L x).length==1)
  have mz (x:V) : x∈Z ↔ (L x).length=0 := by simp [Z,univ]
  have ms (x:V) : x∈S ↔ (L x).length=1 := by simp [S,univ]
  have five : wt (fun x=>(L x).length) U=5*d := by
    have ha (x:V) : wt (fun y=>bit (bb x y)) cir=(L x).length := wtBool _ _
    have hb (i:Label) : wt (fun x=>bit (bb x i)) U=d := by
      rw [wtBool]
      have eq : U.filter (bb · i)=neigh U A (c i) := by
        apply List.filter_congr; intro x hx
        simp [bb,show A x (c i)↔A (c i) x from ⟨sym _ _,sym _ _⟩]
      rw [eq,reg]
    rw [wCong _ _ _ (fun x _=>(ha x).symm),wCross U cir (fun x i=>bit (bb x i))]
    rw [wCong _ _ (fun _=>d) (fun i _=>hb i),wtCon]; rfl
  have eqCount (T:List V) : 2*(T.filter (fun x=>(L x).length==0)).length+
      (T.filter (fun x=>(L x).length==1)).length+wt (fun x=>(L x).length) T=2*T.length := by
    induction T with
    | nil=>rfl
    | cons x T ih=>
      have step: (L x).length=0 ∨ (L x).length=1 ∨ (L x).length=2 := by have:=small x;omega
      rcases step with e|e|e <;> simp [wt,e] at * <;> omega
  refine ⟨Z.length,S.length,?_,?_⟩
  · have := eqCount U; change 2*Z.length+S.length+_=2*U.length at this; omega
  · intro k wk
    let C:=cir.map c
    let Y:=minus U C
    have nc : C.Nodup := by
      change [c 0,c 1,c 2,c 3,c 4].Nodup
      simp [List.nodup_cons]; grind
    have yl : Y.length=U.length-5 := by
      have h:=lenMinus nd nc (fun x _=>univ x); change Y.length+5=U.length at h;omega
    have row (x:V) (hx:x∈Z) : (Y.filter (closed A x)).length=d+1 := by
      have empty : L x=[] := List.length_eq_zero_iff.mp ((mz _).mp hx)
      have no (i:Label) : ¬A x (c i) := fun h=>by have z:=(ml x i).mpr h; simp [empty] at z
      have neq (i:Label) : x≠c i := by intro e;exact no (nxt i) (e ▸ cy i)
      have eq : Y.filter (closed A x)=U.filter (closed A x) := by
        simp only [Y,minus,List.filter_filter]
        apply List.filter_congr
        intro v hv
        by_cases vc:v∈C
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp vc
          simp [closed,neq,no]
        · simp [vc]
      rw [eq,closedSize A U nd univ irr,reg]
    obtain ⟨D,dl,dd⟩ := greedyReal (closed A) (d+1) (by omega) k Z Y
      (ndMinus nd _) Z.length (Nat.le_refl _) row (by simpa only [yl] using wk)
    let pin (x:V) := (L x).headD 0
    obtain ⟨P,⟨pins,tr⟩,pl⟩:=pickPal (S.map pin)
    refine ⟨P.map c++D,?_,by simp at pl ⊢;omega⟩
    intro x
    by_cases xz : x∈Z
    · obtain ⟨z,hz,h⟩ := dd x xz
      exact ⟨z,List.mem_append_right _ hz,of_decide_eq_true h⟩
    have lift (i:Label) (hp:i∈P) (hl:i∈L x) : ∃z∈P.map c++D,x=z ∨ A x z :=
      ⟨c i,List.mem_append_left _ (List.mem_map_of_mem hp),Or.inr ((ml x i).mp hl)⟩
    match e : L x with
    | []=>exact False.elim (xz ((mz x).mpr (by simp [e])))
    | [i]=>
      have xs : x∈S := (ms _).mpr (by simp [e])
      have h:=pins (pin x) (List.mem_map_of_mem xs)
      exact lift i (by simpa [pin,e] using h) (by simp [e])
    | i::j::l=>
      have ni := nL x; rw [e] at ni; simp [List.nodup_cons] at ni
      have hi:i∈L x := by simp [e]
      have hj:j∈L x := by simp [e]
      rcases tr i j (by grind) (nonadj x i j hi hj) with h|h
      · exact lift i h hi
      · exact lift j h hj
private def ringMap (a b c d e : V) (i : Label) : V :=
  match i.val with
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>e
private theorem finFive : ∀i:Label,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
private abbrev numFive (n d:Nat) := ∀z:Fin 4,∀s:Fin 7,
    2*z.val+s.val+5*d=2*n → palCost s.val≤n/2-d+2 ∧
    advance (d+1) (n/2-d+2-palCost s.val) (n-5) z.val=0
private theorem fiveChecks : numFive 15 6 ∧ numFive 17 6 ∧ numFive 21 8 ∧
    numFive 23 8 ∧ numFive 25 10 := by decide +kernel

theorem threeNearPerfect (A : V→V→Prop) (U:List V) (au:∀x,x∈U)
    (nd : U.Nodup) (sym : ∀x y,A x y→A y x) (irr:∀x,¬A x x)
    (tf : ∀x y z,A x y→A y z→¬A z x)
    (d:Nat) (hd : 2≤d) (mind:∀x,d≤(neigh U A x).length) (size:3≤U.length)
    (M : List (Edge V)) (ok:Mat A M) (near:U.length≤2*M.length+1)
    (bad : ¬∃D : List V, Dom A D ∧ D.length+d≤M.length+2) :
    (U.length,d) ∈ [(11,4),(13,4),(19,6)] := by
  classical
  have eight:=eightNearPerfect A U au nd sym irr tf d hd mind size M ok near bad
  obtain ⟨reg,penta,odd,den⟩:=nearPerfectReduction A U au nd sym irr tf d hd mind size M ok near bad
  obtain ⟨u,_⟩ : ∃u,u∈U := by
    cases U with
    | nil=>simp at size
    | cons a l=>exact ⟨a,by simp⟩
  have nz : neigh U A u≠[] := by intro eq;have h:=reg u;rw [eq] at h;simp at h;omega
  obtain ⟨v,hv⟩ : ∃v,v∈neigh U A u := by cases e:neigh U A u <;>simp_all
  have uv := (memN.mp hv).2
  obtain ⟨b,w,a,vb,bw,wa,au'⟩ := penta u v uv
  let c:=ringMap u v b w a
  have dist : [u,v,b,w,a].Nodup := by simp [List.nodup_cons]; grind
  have inj (i j:Label) (eq:c i=c j):i=j := by
    simp [List.nodup_cons] at dist
    rcases finFive i with rfl|rfl|rfl|rfl|rfl <;>
      rcases finFive j with rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | (change False at eq; contradiction) | (simp [c,ringMap] at eq; grind)
  have cy (i:Label):A (c i) (c (nxt i)) := by
    rcases finFive i with rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨z,s,inc,good⟩:=c5Cover A U au nd sym irr tf d reg c inj cy
  by_cases done : (U.length,d) ∈ [(11,4),(13,4),(19,6)]
  · exact done
  have rest : (U.length=15 ∧ d=6) ∨ (U.length=17 ∧ d=6) ∨ (U.length=21 ∧ d=8) ∨
      (U.length=23 ∧ d=8) ∨ (U.length=25 ∧ d=10) := by
    simp at eight done; grind
  have hz : z<4 := by rcases rest with h|h|h|h|h <;> omega
  have hs : s<7 := by rcases rest with h|h|h|h|h <;> omega
  have chk : numFive U.length d := by
    have all := fiveChecks
    rcases rest with ⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩ <;> rw [h,j] <;> grind
  obtain ⟨lim,run⟩ := chk ⟨z,hz⟩ ⟨s,hs⟩ inc
  obtain ⟨D,dom,cost⟩ := good _ run
  change palCost s≤U.length/2-d+2 at lim
  change D.length≤palCost s+(U.length/2-d+2-palCost s) at cost
  exact False.elim (bad ⟨D,dom,by omega⟩)

#print axioms threeNearPerfect

#print axioms one_per_edge
end
end DomMatching

namespace DomMatching
noncomputable section
variable {V : Type}
private theorem greedyPair (A : V→V→Bool) (s : Nat) (positive : 0<s)
    (pair : ∀x y, ∃z,A x z=true ∧ A y z=true) (k : Nat) (X Y : List V) (nd : Y.Nodup) (w : Nat) (start : X.length≤w)
    (rows : ∀x∈X,(Y.filter (A x)).length=s)
    (win : advance s k Y.length w≤2) :
    ∃D : List V, D.length≤k+1 ∧ ∀x∈X, ∃z∈D,A x z=true := by
  classical
  induction k generalizing X Y w with
  | zero =>
    simp [advance] at win
    have sm : X.length≤2 := by omega
    match X with
    | [] => exact ⟨[],by simp,by simp⟩
    | [a] =>
      obtain ⟨z,h,_⟩ := pair a a
      exact ⟨[z],by simp,by simpa using h⟩
    | [a,b] =>
      obtain ⟨z,ha,hb⟩ := pair a b
      exact ⟨[z],by simp,by simp; grind⟩
    | a::b::c::t => simp at sm
  | succ k ih =>
    by_cases emp : X=[]
    · exact ⟨[],by simp,by simp [emp]⟩
    obtain ⟨x,hx⟩ : ∃x,x∈X := by cases X with
      | nil => contradiction
      | cons b l => exact ⟨b,by simp⟩
    have cap := List.length_filter_le (A x) Y
    rw [rows x hx] at cap
    have pos : 0<Y.length := by omega
    let r' := w*(Y.length-s)/Y.length
    let rem (z : V) := X.filter (fun x=> !(A x z))
    have mcol (z : V) : wt (fun x=>bit (!(A x z))) X=(rem z).length := wtBool X _
    have bound : ∃z∈Y, (rem z).length≤r' := by
      apply Classical.byContradiction
      intro none
      have each (z : V) (hz : z∈Y) : r'+1 ≤ (rem z).length := by
        by_cases good : (rem z).length≤r'
        · exact False.elim (none ⟨z,hz,good⟩)
        · omega
      let f (x z : V) := bit (!(A x z))
      have row (x : V) (hx : x∈X) : wt (f x) Y=Y.length-s := by
        have l:=splitFilter Y (A x)
        rw [rows x hx] at l
        change wt (fun z=>bit (!(A x z))) Y=_
        rw [wtBool]; omega
      have lo := wtLe (fun _=>r'+1) (fun z=>wt (fun x=>f x z) X) Y
        (fun z hz=>by rw [mcol]; exact each z hz)
      have hi := wtLe (fun x=>wt (f x) Y) (fun _=>Y.length-s) X
        (fun x hx=>Nat.le_of_eq (row x hx))
      rw [←wtSwap X Y f,wtCon] at lo
      rw [wtCon] at hi
      have mul := Nat.mul_le_mul_right (Y.length-s) start
      have lt : w*(Y.length-s) < (r'+1)*Y.length :=
        (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
      rw [Nat.mul_comm (r'+1) Y.length] at lt
      omega
    obtain ⟨z,hz,shr⟩ := bound
    let Z := minus Y [z]
    have ysize : Z.length+1=Y.length := lenMinus nd (by simp)
      (show [z]⊆Y by intro t ht; simp at ht; simpa [ht] using hz)
    have eqz : Z.length=Y.length-1 := by omega
    have keep (x : V) (hx : x∈rem z) : (Z.filter (A x)).length=s := by
      obtain ⟨hX,notz⟩ := List.mem_filter.mp hx
      have no : A x z = false := by simpa using notz
      have eq : Z.filter (A x)=Y.filter (A x) := by
        dsimp [Z,minus]
        rw [List.filter_filter]
        apply List.filter_congr
        intro y hy
        by_cases v : y=z
        · subst y; simp [no]
        · simp [v]
      rw [eq,rows x hX]
    have wp : w≠0 := by have : 0<X.length := List.length_pos_iff.mpr emp; omega
    have next : advance s k Z.length r'≤2 := by simpa only [eqz,r',advance,wp,ite_false] using win
    obtain ⟨D,sz,dom⟩ := ih (rem z) Z (ndMinus nd _) r' shr keep next
    refine ⟨z::D,by simp; omega,?_⟩
    intro x hx
    by_cases cov : A x z=true
    · exact ⟨z,by simp,cov⟩
    · have xr : x ∈ rem z := by simp [rem,hx,cov]
      obtain ⟨y,hy,h⟩ := dom x xr
      exact ⟨y,by simp [hy],h⟩

private theorem beginPair (A : V→V→Prop) (U C X : List V) (au : ∀x,x∈U)
    (nd : U.Nodup) (cn : C.Nodup) (pair : ∀x y,∃z, closed A x z=true ∧ closed A y z=true) (s k : Nat) (spos : 0<s)
    (reg : ∀x,(U.filter (closed A x)).length=s)
    (mx : ∀x,x∈X ↔ ¬∃z∈C,x=z ∨ A x z)
    (win : advance s k (U.length-C.length) X.length≤2) :
    ∃ D : List V, Dom A D ∧ D.length≤C.length+k+1 := by
  classical
  let Y := minus U C
  have ys := lenMinus nd cn (fun z _=>au z)
  have yl : Y.length=U.length-C.length := by dsimp [Y];omega
  have row (x : V) (hx:x∈X) : (Y.filter (closed A x)).length=s := by
    have no := (mx x).mp hx
    have eq : Y.filter (closed A x)=U.filter (closed A x) := by
      dsimp [Y,minus]
      rw [List.filter_filter]
      apply List.filter_congr
      intro z hz
      by_cases mem : z∈C
      · have bad : ¬(x=z ∨ A x z) := fun p=>no ⟨z,mem,p⟩
        simp [closed,mem,bad]
      · simp [mem]
    rw [eq,reg]
  obtain ⟨D,le,dom⟩ := greedyPair (closed A) s spos pair k X Y (ndMinus nd C) X.length
    (Nat.le_refl _) row (by simpa only [yl] using win)
  refine ⟨C++D,?_,by simp; omega⟩
  intro x
  by_cases old : ∃z∈C,x=z ∨ A x z
  · obtain ⟨z,hz,a⟩ := old
    exact ⟨z,List.mem_append_left _ hz,a⟩
  · obtain ⟨z,hz,a⟩ := dom x ((mx x).mpr old)
    exact ⟨z,List.mem_append_right _ hz,of_decide_eq_true a⟩

private theorem apartOrEdgeFinish (A : V→V→Prop) (U:List V) (au:∀x,x∈U)
    (nd : U.Nodup) (sym : ∀x y,A x y→A y x) (irr:∀x,¬A x x)
    (tf : ∀x y z,A x y→A y z→¬A z x)
    (d:Nat) (reg:∀x,(neigh U A x).length=d)
    (par : (U.length=13 ∧ d=4) ∨ (U.length=19 ∧ d=6))
    (u v:V) (uv:A u v) :
    ∃D : List V,Dom A D ∧ D.length+d≤U.length/2+2 := by
  classical
  have row (x:V) : (U.filter (closed A x)).length=d+1 := by rw [closedSize A U nd au irr,reg]
  by_cases pair : ∀x y,∃z,closed A x z=true ∧ closed A y z=true
  · let T := neigh U A u ++ neigh U A v
    have ne : u≠v := by intro e;subst v;exact irr u uv
    have nt:T.Nodup := List.nodup_append.mpr ⟨nd.sublist List.filter_sublist,nd.sublist List.filter_sublist,by
      intro x hx y hy eq;subst y;exact tf u v x uv (memN.mp hy).2 (sym _ _ (memN.mp hx).2)⟩
    have len := lenMinus nd nt (fun x _=>au x)
    have ts:T.length=2*d := by simp [T,reg];omega
    let X:=minus U T
    have xl:X.length=U.length-2*d := by dsimp [X];omega
    have mx (x:V): x∈X ↔ ¬∃z∈[u,v],x=z ∨ A x z := by
      simp [X,T,memN,au]; grind
    let k:=if d=4 then 1 else 2
    have win : advance (d+1) k (U.length-[u,v].length) X.length≤2 := by
      rw [xl];rcases par with ⟨a,b⟩|⟨a,b⟩ <;> simp [k,a,b,advance]
    obtain ⟨D,dom,sz⟩:=beginPair A U [u,v] X au nd (by simp [ne]) pair _ k (by omega) row mx win
    refine ⟨D,dom,?_⟩
    rcases par with ⟨a,b⟩|⟨a,b⟩ <;>simp [k,b] at sz <;>omega
  · obtain ⟨a,b,dis⟩ : ∃a b,¬∃z,closed A a z=true ∧ closed A b z=true := by
      apply Classical.byContradiction
      intro no
      exact pair (fun x y=>Classical.byContradiction (fun h=>no ⟨x,y,h⟩))
    have reflC (x:V) : closed A x x=true := by simp [closed]
    have ne : a≠b := by intro e; subst b;exact dis ⟨a,reflC _,reflC _⟩
    let T:=U.filter (closed A a) ++ U.filter (closed A b)
    have nt:T.Nodup := List.nodup_append.mpr ⟨nd.sublist List.filter_sublist,nd.sublist List.filter_sublist,by
      intro x hx y hy eq;subst y;exact dis ⟨x,(List.mem_filter.mp hx).2,(List.mem_filter.mp hy).2⟩⟩
    have len:=lenMinus nd nt (fun x _=>au x)
    have ts:T.length=2*(d+1) := by simp [T,row];omega
    let X:=minus U T
    have xl:X.length=U.length-2*(d+1) := by dsimp [X];omega
    have mx (x:V): x∈X ↔ ¬∃z∈[a,b],x=z ∨ A x z := by
      simp [X,T,au,closed]; grind
    let k:=if d=4 then 2 else 3
    have win : advance (d+1) k (U.length-[a,b].length) X.length=0 := by
      rw [xl];rcases par with ⟨s,t⟩|⟨s,t⟩ <;>simp [k,s,t,advance]
    obtain ⟨D,dom,sz⟩:=beginGreedy A U [a,b] X au nd (by simp [ne]) _ k (by omega) row mx win
    refine ⟨D,dom,?_⟩
    rcases par with ⟨s,t⟩|⟨s,t⟩ <;>simp [k,t] at sz <;>omega

private theorem c5CoverWitness (A : V→V→Prop) (U : List V) (univ:∀x,x∈U) (nd:U.Nodup)
    (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x) (tf:∀x y z,A x y→A y z→¬A z x)
    (d:Nat) (reg:∀x,(neigh U A x).length=d)
    (c:Label→V) (inj : ∀i j,c i=c j→i=j) (cy:∀i,A (c i) (c (nxt i))) :
    ∃(z s:Nat), 2*z+s+5*d=2*U.length ∧ (z≠0 → ∃x,(∀i,¬A x (c i)) ∧ (z=1→∀y,(∀i,¬A y (c i))→y=x)) ∧ ∀k,
      advance (d+1) k (U.length-5) z=0 →
      ∃D:List V,Dom A D ∧ D.length≤palCost s+k := by
  classical
  let bb (x:V) (i:Label) : Bool := decide (A x (c i))
  let L (x:V) := cir.filter (bb x)
  have ml (x:V) (i:Label) : i∈L x ↔ A x (c i) := by simp [L,bb,pall]
  have nL (x:V) : (L x).Nodup := List.Nodup.sublist List.filter_sublist (by decide : cir.Nodup)
  have nonadj (x:V) (a b:Label) (ha:a∈L x) (hb:b∈L x) : ¬ring a b := by
    intro h; have av := (ml x a).mp ha; have bv := (ml x b).mp hb
    rcases h with rfl|rfl
    · exact tf x _ _ av (cy _) (sym _ _ bv)
    · exact tf x _ _ bv (cy _) (sym _ _ av)
  have small (x:V) : (L x).length≤2 := by
    generalize eq : L x=l
    match l with
    | [] => decide
    | [_]=>simp
    | [_,_]=>simp
    | a::b::e::xs=>
      have no := nL x; rw [eq] at no; simp [List.nodup_cons] at no
      have ma : a∈L x := by simp [eq]
      have mb : b∈L x := by simp [eq]
      have me : e∈L x := by simp [eq]
      have bad := trip a b e (by grind) (by grind) (by grind)
      rcases bad with h|h|h <;> first | exact False.elim (nonadj x a b ma mb h) | exact False.elim (nonadj x b e mb me h) | exact False.elim (nonadj x a e ma me h)
  let Z:=U.filter (fun x=> (L x).length==0)
  let S:=U.filter (fun x=> (L x).length==1)
  have mz (x:V) : x∈Z ↔ (L x).length=0 := by simp [Z,univ]
  have ms (x:V) : x∈S ↔ (L x).length=1 := by simp [S,univ]
  have five : wt (fun x=>(L x).length) U=5*d := by
    have ha (x:V) : wt (fun y=>bit (bb x y)) cir=(L x).length := wtBool _ _
    have hb (i:Label) : wt (fun x=>bit (bb x i)) U=d := by
      rw [wtBool]
      have eq : U.filter (bb · i)=neigh U A (c i) := by
        apply List.filter_congr; intro x hx
        simp [bb,show A x (c i)↔A (c i) x from ⟨sym _ _,sym _ _⟩]
      rw [eq,reg]
    rw [wCong _ _ _ (fun x _=>(ha x).symm),wCross U cir (fun x i=>bit (bb x i))]
    rw [wCong _ _ (fun _=>d) (fun i _=>hb i),wtCon]; rfl
  have eqCount (T:List V) : 2*(T.filter (fun x=>(L x).length==0)).length+
      (T.filter (fun x=>(L x).length==1)).length+wt (fun x=>(L x).length) T=2*T.length := by
    induction T with
    | nil=>rfl
    | cons x T ih=>
      have step: (L x).length=0 ∨ (L x).length=1 ∨ (L x).length=2 := by have:=small x;omega
      rcases step with e|e|e <;> simp [wt,e] at * <;> omega
  refine ⟨Z.length,S.length,?_,?_,?_⟩
  · have := eqCount U; change 2*Z.length+S.length+_=2*U.length at this; omega
  · intro ne
    have emptyIff (x:V) : x∈Z ↔ ∀i,¬A x (c i) := by
      rw [mz,List.length_eq_zero_iff]
      constructor
      · intro e i hi
        have h: i∈L x := (ml x i).mpr hi
        simp [e] at h
      · intro h
        cases e:L x with
        | nil=>rfl
        | cons j t=>
          exact False.elim (h j ((ml x j).mp (by simp [e])))
    cases ez : Z with
    | nil=>simp [ez] at ne
    | cons x xs=>
      refine ⟨x,(emptyIff x).mp (by simp [ez]),?_⟩
      intro one y hy
      have eq : xs=[] := by simpa using one
      have mem := (emptyIff y).mpr hy
      simpa [ez,eq] using mem
  · intro k wk
    let C:=cir.map c
    let Y:=minus U C
    have nc : C.Nodup := by
      change [c 0,c 1,c 2,c 3,c 4].Nodup
      simp [List.nodup_cons]; grind
    have yl : Y.length=U.length-5 := by
      have h:=lenMinus nd nc (fun x _=>univ x); change Y.length+5=U.length at h;omega
    have row (x:V) (hx:x∈Z) : (Y.filter (closed A x)).length=d+1 := by
      have empty : L x=[] := List.length_eq_zero_iff.mp ((mz _).mp hx)
      have no (i:Label) : ¬A x (c i) := fun h=>by have z:=(ml x i).mpr h; simp [empty] at z
      have neq (i:Label) : x≠c i := by intro e;exact no (nxt i) (e ▸ cy i)
      have eq : Y.filter (closed A x)=U.filter (closed A x) := by
        simp only [Y,minus,List.filter_filter]
        apply List.filter_congr
        intro v hv
        by_cases vc:v∈C
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp vc
          simp [closed,neq,no]
        · simp [vc]
      rw [eq,closedSize A U nd univ irr,reg]
    obtain ⟨D,dl,dd⟩ := greedyReal (closed A) (d+1) (by omega) k Z Y
      (ndMinus nd _) Z.length (Nat.le_refl _) row (by simpa only [yl] using wk)
    let pin (x:V) := (L x).headD 0
    obtain ⟨P,⟨pins,tr⟩,pl⟩:=pickPal (S.map pin)
    refine ⟨P.map c++D,?_,by simp at pl ⊢;omega⟩
    intro x
    by_cases xz : x∈Z
    · obtain ⟨z,hz,h⟩ := dd x xz
      exact ⟨z,List.mem_append_right _ hz,of_decide_eq_true h⟩
    have lift (i:Label) (hp:i∈P) (hl:i∈L x) : ∃z∈P.map c++D,x=z ∨ A x z :=
      ⟨c i,List.mem_append_left _ (List.mem_map_of_mem hp),Or.inr ((ml x i).mp hl)⟩
    match e : L x with
    | []=>exact False.elim (xz ((mz x).mpr (by simp [e])))
    | [i]=>
      have xs : x∈S := (ms _).mpr (by simp [e])
      have h:=pins (pin x) (List.mem_map_of_mem xs)
      exact lift i (by simpa [pin,e] using h) (by simp [e])
    | i::j::l=>
      have ni := nL x; rw [e] at ni; simp [List.nodup_cons] at ni
      have hi:i∈L x := by simp [e]
      have hj:j∈L x := by simp [e]
      rcases tr i j (by grind) (nonadj x i j hi hj) with h|h
      · exact lift i h hi
      · exact lift j h hj

private theorem twoPins : ∀i j:Label,
  j=i ∨ ring j i ∨ j=nxt (nxt i) ∨ ring j (nxt (nxt i)) := by decide

theorem nearPerfectAll (A : V→V→Prop) (U:List V) (au:∀x,x∈U)
    (nd : U.Nodup) (sym : ∀x y,A x y→A y x) (irr:∀x,¬A x x)
    (tf : ∀x y z,A x y→A y z→¬A z x)
    (d:Nat) (hd : 2≤d) (mind:∀x,d≤(neigh U A x).length) (size:3≤U.length)
    (M : List (Edge V)) (ok:Mat A M) (near:U.length≤2*M.length+1) :
    ∃D : List V, Dom A D ∧ D.length+d≤M.length+2 := by
  classical
  apply Classical.byContradiction
  intro bad
  have three:=threeNearPerfect A U au nd sym irr tf d hd mind size M ok near bad
  obtain ⟨reg,penta,odd,den⟩:=nearPerfectReduction A U au nd sym irr tf d hd mind size M ok near bad
  obtain ⟨u,_⟩ : ∃u,u∈U := by
    cases U with
    | nil=>simp at size
    | cons a l=>exact ⟨a,by simp⟩
  have nz : neigh U A u≠[] := by intro eq;have h:=reg u;rw [eq] at h;simp at h;omega
  obtain ⟨v,hv⟩ : ∃v,v∈neigh U A u := by cases e:neigh U A u <;>simp_all
  have uv := (memN.mp hv).2
  obtain ⟨b,w,a,vb,bw,wa,au'⟩ := penta u v uv
  let c:=ringMap u v b w a
  have dist : [u,v,b,w,a].Nodup := by simp [List.nodup_cons]; grind
  have inj (i j:Label) (eq:c i=c j):i=j := by
    simp [List.nodup_cons] at dist
    rcases finFive i with rfl|rfl|rfl|rfl|rfl <;>
      rcases finFive j with rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | (change False at eq; contradiction) | (simp [c,ringMap] at eq; grind)
  have cy (i:Label):A (c i) (c (nxt i)) := by
    rcases finFive i with rfl|rfl|rfl|rfl|rfl <;> assumption

  have cases3 : (U.length=11 ∧ d=4) ∨ (U.length=13 ∧ d=4) ∨ (U.length=19 ∧ d=6) := by
    simpa using three
  rcases cases3 with ⟨ord,deg⟩ | rem
  · obtain ⟨z,s,inc,wit,good⟩:=c5CoverWitness A U au nd sym irr tf d reg c inj cy
    by_cases hz:z=0
    · have hs:s=2 := by omega
      obtain ⟨D,dom,sz⟩:=good 0 (by simp [advance,hz])
      simp [hs,palCost] at sz
      exact bad ⟨D,dom,by omega⟩
    · have one:z=1 := by omega
      obtain ⟨p,nop,uniq⟩:=wit hz
      let C:=cir.map c
      let B:=U.filter (closed A p)
      have bn:B.Nodup:=nd.sublist List.filter_sublist
      have bl:B.length=5:=by dsimp [B];rw [closedSize A U nd au irr,reg,deg]
      have disj (i:Label) : c i∉B := by
        have ne : p≠c i := by intro e;exact nop (nxt i) (e ▸ cy i)
        simp [B,closed,ne,nop]
      have nc:C.Nodup:=by
        change [c 0,c 1,c 2,c 3,c 4].Nodup
        simp [List.nodup_cons];grind
      have both:(C++B).Nodup:=List.nodup_append.mpr ⟨nc,bn,by
        intro x hx y hy eq;subst y
        obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
        exact disj i hy⟩
      let X:=minus U (C++B)
      have len:=lenMinus nd both (fun x _=>au x)
      have cl:C.length=5:=by simp [C,cir]
      have xl:X.length=1:=by change X.length+(C++B).length=U.length at len;rw [List.length_append,cl,bl] at len;omega
      obtain ⟨y,ey⟩ : ∃y,X=[y] := by
        cases e:X with
        | nil=>simp [e] at xl
        | cons y ys=>
          have l:ys=[]:=by simpa [e] using xl
          exact ⟨y,by simp [l]⟩
      have ym:y∈X:=by simp [ey]
      have ynot:=((memMinus ..).mp ym).2
      have pb:p∈B:=by simp [B,closed,au]
      obtain ⟨i,yi⟩ : ∃i,A y (c i) := by
        apply Classical.byContradiction
        intro no
        have eq:=uniq one y (fun j h=>no ⟨j,h⟩)
        exact ynot (List.mem_append_right _ (eq ▸ pb))
      let j:=nxt (nxt i)
      have adj (a b:Label) (h:ring a b) : A (c a) (c b) := by
        rcases h with rfl|rfl
        · exact cy _
        · exact sym _ _ (cy _)
      refine bad ⟨[p,c i,c j],?_,by simp;omega⟩
      intro x
      by_cases bc:x∈B
      · exact ⟨p,by simp,by
          have h:=of_decide_eq_true (List.mem_filter.mp bc).2
          change p=x ∨ A p x at h
          rcases h with h|h
          · exact Or.inl h.symm
          · exact Or.inr (sym _ _ h)⟩
      by_cases cc:x∈C
      · obtain ⟨t,_,rfl⟩:=List.mem_map.mp cc
        rcases twoPins i t with h|h|h|h
        · exact ⟨c i,by simp,Or.inl (congrArg c h)⟩
        · exact ⟨c i,by simp,Or.inr (adj _ _ h)⟩
        · exact ⟨c j,by simp,Or.inl (congrArg c h)⟩
        · exact ⟨c j,by simp,Or.inr (adj _ _ h)⟩
      have xm:x∈X:=(memMinus ..).mpr ⟨au _,by simp [cc,bc]⟩
      have eq:x=y:=by simpa [ey] using xm
      exact ⟨c i,by simp,Or.inr (eq ▸ yi)⟩
  · obtain ⟨D,dom,sz⟩:=apartOrEdgeFinish A U au nd sym irr tf d reg rem u v uv
    exact bad ⟨D,dom,by omega⟩

#print axioms nearPerfectAll

private theorem sharpEdge (A : V → V → Prop) (U : List V) (allU : ∀ x, x∈U)
    (nd : U.Nodup) (sym : ∀ x y,A x y→A y x) (irr : ∀ x,¬A x x)
    (tf : ∀ x y z,A x y→ A y z→ ¬A z x)
    (d : Nat) (hd : 2≤d) (mind : ∀ x, d≤(neigh U A x).length)
    (u v : V) (uv : A u v) :
    ∃ (D : List V) (h t : Nat), Dom A D ∧
      (neigh U A u).length+(neigh U A v).length=2*d+t ∧ h*d+2≤2*d+t ∧
      2*(D.length+d)+t ≤ U.length+4+h := by
  classical
  let N := neigh U A
  have mn (x : V) : d≤(N x).length := mind x
  have nod (x : V) : (N x).Nodup := nd.sublist List.filter_sublist
  have ne : u≠v := by intro h; subst v; exact irr u uv
  have mem (w x : V) : x∈N w ↔ A w x := by simp [N,memN,allU]
  let T := N u ++ N v
  have nt : T.Nodup := List.nodup_append.mpr ⟨nod u,nod v,by
    intro x hx y hy eq; subst y
    exact tf u v x uv ((mem v x).mp hy) (sym _ _ ((mem u x).mp hx))⟩
  have mt (x : V) : x∈T ↔ A u x ∨ A v x := by simp [T,mem]
  let R := minus U T
  have mr (x : V) : x∈R ↔ ¬A u x ∧ ¬A v x := by simp [R,mt,allU]
  have nr := ndMinus nd T
  have lr : R.length+T.length=U.length := lenMinus nd nt (fun x _=>allU x)
  let Q (x : V) := ∃ y∈R,A x y
  let S := R.filter (fun x=>decide (Q x))
  let I := minus R S
  have nS : S.Nodup := nr.sublist List.filter_sublist
  have nI := ndMinus nr S
  have ms (x : V) : x∈S ↔ x∈R ∧ Q x := by simp [S]
  have mi (x : V) : x∈I ↔ x∈R ∧ ¬Q x := by simp [I,ms]; grind
  have li : I.length+S.length=R.length := lenMinus nr nS (fun x h=>((ms x).mp h).1)
  have live (x : V) (hx : x∈S) : ∃ y∈S, A x y := by
    obtain ⟨xr,y,yr,ay⟩ := (ms x).mp hx
    exact ⟨y,(ms y).mpr ⟨yr,x,xr,sym _ _ ay⟩,ay⟩
  obtain ⟨Ds,domS,sizeS⟩ := half A sym irr S live
  obtain ⟨Di,H,domI,subH,ndH,sizeI,apart⟩ := pairCommon A U I allU nI
  let B := minus T [u,v]
  have nn : [u,v].Nodup := by simp [ne]
  have contain : [u,v] ⊆ T := by
    intro x hx; simp at hx; exact (mt x).mpr (by rcases hx with rfl|rfl <;> grind)
  have lb := lenMinus nt nn contain
  change B.length+2=T.length at lb
  have inside (x : V) (hx : x∈H) : N x ⊆ B := by
    intro z hz
    have axz := (mem x z).mp hz
    obtain ⟨xr,iso⟩ := (mi x).mp (subH hx)
    have ux := (mr x).mp xr
    have zt : z∈T := by
      apply Classical.byContradiction
      intro no
      exact iso ⟨z,(memMinus ..).mpr ⟨allU _,no⟩,axz⟩
    apply (memMinus ..).mpr
    refine ⟨zt,?_⟩
    simp; grind
  have pack := flatCount N B H d ndH (fun x _=>nod x) (fun x _=>mn x) inside
    (fun x hx y hy hn z hz zy=>apart x hx y hy hn z ((mem x z).mp hz) ((mem y z).mp zy))
  let t := T.length-2*d
  have lt : T.length=2*d+t := by
    have et : T.length = (N u).length+(N v).length := List.length_append
    have := mn u; have := mn v; dsimp [t]; omega
  obtain ⟨h1,h2⟩ := isolationArithmetic d t H.length hd (by omega)
  let D := u::v::(Ds++Di)
  refine ⟨D,H.length,t,?_,by simpa [T,N] using lt,by omega,?_⟩
  · intro x
    by_cases h : x∈T
    · rcases (mt x).mp h with l|r
      · exact ⟨u,by simp [D],Or.inr (sym _ _ l)⟩
      · exact ⟨v,by simp [D],Or.inr (sym _ _ r)⟩
    have xr : x∈R := (memMinus ..).mpr ⟨allU _,h⟩
    by_cases s : x∈S
    · obtain ⟨y,hy,a⟩ := domS x s
      exact ⟨y,by simp [D,hy],a⟩
    · obtain ⟨y,hy,a⟩ := domI x ((memMinus ..).mpr ⟨xr,s⟩)
      exact ⟨y,by simp [D,hy],a⟩
  · simp [D]; omega


-- A necessary local degree-sum restriction, valid for arbitrary deficiency.
-- h counts residual isolated targets with pairwise disjoint neighborhoods.
theorem deficiencyObstruction (A : V→V→Prop) (U:List V) (au:∀x,x∈U)
    (nd:U.Nodup) (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x)
    (tf:∀x y z,A x y→A y z→¬A z x)
    (d:Nat) (hd:2≤d) (mind:∀x,d≤(neigh U A x).length)
    (M:List (Edge V)) (ok:Mat A M) (size:3≤U.length) :
    (∃D:List V,Dom A D ∧ D.length+d≤M.length+2) ∨
    (2*M.length+2≤U.length ∧ ∀u v,A u v →
        let t := (neigh U A u).length+(neigh U A v).length-2*d
        (d-1)*t+2≤d*(U.length-2*M.length)) := by
  classical
  by_cases yes:∃D:List V,Dom A D ∧ D.length+d≤M.length+2
  · exact Or.inl yes
  right
  have miss:2*M.length+2≤U.length := by
    apply Classical.byContradiction
    intro no
    exact yes (nearPerfectAll A U au nd sym irr tf d hd mind size M ok (by omega))
  refine ⟨miss,?_⟩
  intro u v uv
  obtain ⟨D,h,t,dom,deg,pack,bound⟩:=sharpEdge A U au nd sym irr tf d hd mind u v uv
  have gt : M.length+3≤D.length+d := by
    apply Classical.byContradiction;intro no
    exact yes ⟨D,dom,by omega⟩
  let q:=U.length-2*M.length
  have count:U.length=2*M.length+q:=by dsimp [q];omega
  have sub:t+2≤q+h:=by omega
  have mult:=Nat.mul_le_mul_left d sub
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm d h] at mult
  have de:d=(d-1)+1:=by omega
  have mi:d*t=(d-1)*t+t := by
    conv => lhs; rw [de,Nat.add_mul,Nat.one_mul]
  dsimp only
  rw [show (neigh U A u).length+(neigh U A v).length-2*d=t by omega]
  change _≤d*q
  omega
#print axioms deficiencyObstruction


def blockBudget (K:List (List V)) : Nat := (K.map fun L=>L.length/2).sum

private theorem coverBlocks (A:V→V→Prop) (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x)
    (K:List (List V)) (live:∀L∈K,∀x∈L,∃y∈L,A x y) :
    ∃D:List V,D.length≤blockBudget K ∧ ∀L∈K,part A L D := by
  induction K with
  | nil=>exact ⟨[],by simp [blockBudget],by simp⟩
  | cons L K ih=>
    obtain ⟨B,dom,bl⟩:=half A sym irr L (live L (by simp))
    obtain ⟨E,el,dd⟩:=ih (fun T h=>live T (by simp [h]))
    refine ⟨B++E,?_,?_⟩
    · change (B++E).length≤L.length/2+blockBudget K
      rw [List.length_append];omega
    · intro T h x hx
      rcases List.mem_cons.mp h with rfl|h
      · obtain ⟨z,hz,adj⟩:=dom x hx
        exact ⟨z,List.mem_append_left _ hz,adj⟩
      · obtain ⟨z,hz,adj⟩:=dd T h x hx
        exact ⟨z,List.mem_append_right _ hz,adj⟩

-- S is a separator; K lists its non-singleton components. The lemma even
-- allows overlaid blocks, since an upper bound is all that is needed.
theorem singletonBarrierBudget (A:V→V→Prop) (U S:List V) (K:List (List V))
    (nd:U.Nodup) (sn:S.Nodup) (_au:∀x,x∈U)
    (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x)
    (d:Nat) (hd:0<d) (mind:∀x,d≤(neigh U A x).length)
    (live:∀L∈K,∀x∈L,∃y∈L,A x y)
    (isol:∀x,x∉S→(¬∃L∈K,x∈L)→∀y,A x y→y∈S)
    (singleton:∃w, w∉S ∧ ¬∃L∈K,w∈L) :
    ∃D:List V,Dom A D ∧ D.length+d≤S.length+blockBudget K+2 := by
  classical
  obtain ⟨w,ws,wk⟩:=singleton
  obtain ⟨E,el,dd⟩:=coverBlocks A sym irr K live
  let B:=(neigh U A w).take (d-1)
  have bl:B.length=d-1:=by
    have h:=mind w
    simp [B,List.length_take,Nat.min_eq_left (show d-1≤(neigh U A w).length by omega)]
  have hit (z:V) (hz:z∈B) : A w z := (memN.mp ((List.take_sublist ..).subset hz)).2
  have bn:B.Nodup:=List.Nodup.sublist (List.take_sublist ..) (nd.sublist List.filter_sublist)
  have inc:B⊆S:=fun z hz=>isol w ws wk z (hit z hz)
  let T:=minus S B
  have tl:T.length+B.length=S.length:=lenMinus sn bn inc
  refine ⟨w::(T++E),?_,by simp;omega⟩
  intro x
  by_cases xb:x∈B
  · exact ⟨w,by simp,Or.inr (sym _ _ (hit x xb))⟩
  by_cases xs:x∈S
  · have xt:x∈T:=(memMinus ..).mpr ⟨xs,xb⟩
    exact ⟨x,by simp [xt],Or.inl rfl⟩
  by_cases xx:∃L∈K,x∈L
  · obtain ⟨L,hl,hx⟩:=xx
    obtain ⟨z,hz,adj⟩:=dd L hl x hx
    exact ⟨z,by simp [hz],adj⟩
  obtain ⟨z,hz,zb⟩:∃z∈neigh U A x,z∉B:=by
    apply Classical.byContradiction;intro none
    have sub:neigh U A x⊆B:=fun z hz=>Classical.byContradiction (fun no=>none ⟨z,hz,no⟩)
    have hn:(neigh U A x).Nodup:=nd.sublist List.filter_sublist
    have h:=hn.length_le_of_subset sub
    have low:=mind x
    omega
  have adj:=(memN.mp hz).2
  have zt:z∈T:=(memMinus ..).mpr ⟨isol x xs xx z adj,zb⟩
  exact ⟨z,by simp [zt],Or.inr adj⟩

#print axioms singletonBarrierBudget


-- Local budget on a non-singleton component adjoining a separator.
-- Outside this component no edges are needed except that its boundary lies in F.
theorem incidentBarrierBlock (A:V→V→Prop) (U F K:List V) (allU:∀x,x∈U)
    (nd:U.Nodup) (nf:F.Nodup) (nk:K.Nodup)
    (apartK:∀x∈K,x∉F)
    (sep:∀x∈K,∀y,A x y→y∈K ∨ y∈F)
    (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x) (tf:∀x y z,A x y→A y z→¬A z x)
    (d:Nat) (hd:2≤d) (mind:∀x,d≤(neigh U A x).length)
    (u v:V) (uk:u∈K) (vk:v∈K) (uv:A u v) (touch:∃f∈F,A u f) :
    ∃D:List V, (∀x∈F++K,∃z∈D,x=z ∨ A x z) ∧ D.length+d≤F.length+K.length/2+2 := by
  classical
  let N := neigh U A
  have mn (x : V) : d≤(N x).length := mind x
  have nod (x : V) : (N x).Nodup := nd.sublist List.filter_sublist
  have ne : u≠v := by intro h; subst v; exact irr u uv
  have mem (w x : V) : x∈N w ↔ A w x := by simp [N,memN,allU]
  let T := N u ++ N v
  have nt : T.Nodup := List.nodup_append.mpr ⟨nod u,nod v,by
    intro x hx y hy eq; subst y
    exact tf u v x uv ((mem v x).mp hy) (sym _ _ ((mem u x).mp hx))⟩
  have mt (x : V) : x∈T ↔ A u x ∨ A v x := by simp [T,mem]
  let Z:=T.filter (fun x=>decide (x∈F))
  have nz:Z.Nodup:=nt.sublist List.filter_sublist
  have mz (x:V):x∈Z ↔ x∈T ∧ x∈F:=by simp [Z]
  have zp:0<Z.length:=by
    obtain ⟨f,hf,uf⟩:=touch
    have m: f∈Z := (mz _).mpr ⟨(mt _).mpr (Or.inl uf),hf⟩
    exact List.length_pos_iff.mpr (fun e=>by simp [e] at m)
  let J:=minus F Z
  let P:=minus T Z
  have jl:J.length+Z.length=F.length:=lenMinus nf nz (fun x h=>((mz x).mp h).2)
  have pl:P.length+Z.length=T.length:=lenMinus nt nz (fun x h=>((mz x).mp h).1)
  have mp (x:V):x∈P ↔ x∈T ∧ x∉F:=by simp [P,mz];grind
  have mj (x:V):x∈J ↔ x∈F ∧ x∉T:=by simp [J,mz];grind
  have pin:P⊆K:=by
    intro x hx
    obtain ⟨xt,xf⟩:=(mp x).mp hx
    rcases (mt x).mp xt with h|h
    · exact (sep u uk x h).resolve_right xf
    · exact (sep v vk x h).resolve_right xf
  let R:=minus K P
  have nr:=ndMinus nk P
  have lr:R.length+P.length=K.length:=lenMinus nk (ndMinus nt Z) pin
  have mr (x:V):x∈R ↔ x∈K ∧ ¬A u x ∧ ¬A v x:=by
    simp [R,mp,mt];grind
  let Q (x:V):=∃y∈R,A x y
  let S:=R.filter (fun x=>decide (Q x))
  let I0:=minus R S
  let I:=I0.filter fun x=>decide (¬∃j∈J,A x j)
  have nS:S.Nodup:=nr.sublist List.filter_sublist
  have nI:I.Nodup:=(ndMinus nr S).sublist List.filter_sublist
  have ms (x:V):x∈S ↔ x∈R ∧ Q x := by simp [S]
  have mi (x:V):x∈I ↔ x∈R ∧ ¬Q x ∧ ¬∃j∈J,A x j:=by simp [I,I0,ms];grind
  have li0:I0.length+S.length=R.length:=lenMinus nr nS (fun x h=>((ms x).mp h).1)
  have li:I.length+S.length≤R.length:=by
    have l:I.length≤I0.length:=List.length_filter_le ..;omega
  have live (x : V) (hx : x∈S) : ∃ y∈S, A x y := by
    obtain ⟨xr,y,yr,ay⟩ := (ms x).mp hx
    exact ⟨y,(ms y).mpr ⟨yr,x,xr,sym _ _ ay⟩,ay⟩
  obtain ⟨Ds,domS,sizeS⟩ := half A sym irr S live
  obtain ⟨Di,H,domI,subH,ndH,sizeI,apart⟩ := pairCommon A U I allU nI
  let B := minus T [u,v]
  have nn : [u,v].Nodup := by simp [ne]
  have contain : [u,v] ⊆ T := by
    intro x hx; simp at hx; exact (mt x).mpr (by rcases hx with rfl|rfl <;> grind)
  have lb := lenMinus nt nn contain
  change B.length+2=T.length at lb
  have inside (x:V) (hx:x∈H):N x⊆B:=by
    intro z hz
    have axz:=(mem x z).mp hz
    obtain ⟨xr,iso,jno⟩:=(mi x).mp (subH hx)
    obtain ⟨xk,un,vn⟩:=(mr x).mp xr
    have zt:z∈T:=by
      apply Classical.byContradiction;intro no
      rcases sep x xk z axz with zk|zf
      · exact iso ⟨z,(memMinus ..).mpr ⟨zk,fun p=>no ((mp _).mp p).1⟩,axz⟩
      · exact jno ⟨z,(mj _).mpr ⟨zf,no⟩,axz⟩
    apply (memMinus ..).mpr;refine ⟨zt,?_⟩;simp;grind
  have pack := flatCount N B H d ndH (fun x _=>nod x) (fun x _=>mn x) inside
    (fun x hx y hy hn z hz zy=>apart x hx y hy hn z ((mem x z).mp hz) ((mem y z).mp zy))
  let t := T.length-2*d
  have lt : T.length=2*d+t := by
    have et : T.length = (N u).length+(N v).length := List.length_append
    have := mn u; have := mn v; dsimp [t]; omega
  obtain ⟨h1,h2⟩ := isolationArithmetic d t H.length hd (by omega)
  let D:=u::v::(J++Ds++Di)
  refine ⟨D,?_,by simp [D];omega⟩
  intro x hx
  by_cases xt:x∈T
  · rcases (mt x).mp xt with h|h
    · exact ⟨u,by simp [D],Or.inr (sym _ _ h)⟩
    · exact ⟨v,by simp [D],Or.inr (sym _ _ h)⟩
  rcases List.mem_append.mp hx with xf|xk
  · have xj: x∈J := (mj _).mpr ⟨xf,xt⟩
    exact ⟨x,by simp [D,xj],Or.inl rfl⟩
  have xr:x∈R:=(memMinus ..).mpr ⟨xk,fun a=>xt ((mp x).mp a).1⟩
  by_cases xs:x∈S
  · obtain ⟨z,hz,adj⟩:=domS x xs
    exact ⟨z,by simp [D,hz],adj⟩
  by_cases fj:∃j∈J,A x j
  · obtain ⟨z,hz,adj⟩:=fj
    exact ⟨z,by simp [D,hz],Or.inr adj⟩
  have xi:x∈I:=(mi _).mpr ⟨xr,fun q=>xs ((ms x).mpr ⟨xr,q⟩),fj⟩
  obtain ⟨z,hz,adj⟩:=domI x xi
  exact ⟨z,by simp [D,hz],adj⟩
#print axioms incidentBarrierBlock


-- The tight-separator certificate used below is purely a statement about
-- a vertex partition and matching size: it contains NO domination hypothesis.
def BarrierData (A:V→V→Prop) (F:List V) (B:List (List V)) (m:Nat) : Prop :=
  F.Nodup ∧ F≠[] ∧ F.length+blockBudget B≤m ∧
  (∀L∈B,L.Nodup ∧ (∀x∈L,x∉F) ∧ (∀x∈L,∃y∈L,A x y) ∧
    (∀x∈L,∀y,A x y→y∈L ∨ y∈F)) ∧
  (∀x,x∉F→(¬∃L∈B,x∈L)→∀y,A x y→y∈F)

def CutConnected (A:V→V→Prop) :=
  ∀S:List V, (∃x,x∈S)→(∃x,x∉S)→∃u∈S,∃v,v∉S ∧ A u v

theorem tightSeparatorSuffices (A:V→V→Prop) (U:List V) (au:∀x,x∈U) (nd:U.Nodup)
    (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x) (tf:∀x y z,A x y→A y z→¬A z x)
    (conn:CutConnected A) (d:Nat) (hd:2≤d) (mind:∀x,d≤(neigh U A x).length)
    (size:3≤U.length) (M:List (Edge V)) (ok:Mat A M)
    (cert:∃F B,BarrierData A F B M.length):
    ∃D:List V,Dom A D ∧ D.length+d≤M.length+2 := by
  classical
  obtain ⟨F,B,nf,ne,budget,each,isol⟩:=cert
  have live:=fun L h=>(each L h).2.2.1
  by_cases sing:∃w,w∉F ∧ ¬∃L∈B,w∈L
  · obtain ⟨D,dom,sz⟩:=singletonBarrierBudget A U F B nd nf au sym irr d (by omega) mind live isol sing
    exact ⟨D,dom,by omega⟩
  have nonempty:∃x,x∈F:=by cases F with
    | nil=>contradiction
    | cons x T=>exact ⟨x,by simp⟩
  have outside:∃x,x∉F:=by
    apply Classical.byContradiction;intro no
    have inc:U⊆F:=fun x _=>Classical.byContradiction (fun h=>no ⟨x,h⟩)
    have ub:=nd.length_le_of_subset inc
    have lb:=ok.1.length_le_of_subset (l₂:=U) (fun x _=>au x)
    rw [endSize] at lb
    omega
  obtain ⟨f,hf,u,uf,fu⟩:=conn F nonempty outside
  have covers (x:V) (hx:x∉F):∃L∈B,x∈L:=Classical.byContradiction (fun h=>sing ⟨x,hx,h⟩)
  obtain ⟨K,hK,uk⟩:=covers u uf
  obtain ⟨v,vk,uv⟩:=live K hK u uk
  obtain ⟨nk,apartK,_,boundary⟩:=each K hK
  obtain ⟨D,loc,sz⟩:=incidentBarrierBlock A U F K au nd nf nk apartK boundary sym irr tf d hd mind
    u v uk vk uv ⟨f,hf,sym _ _ fu⟩
  obtain ⟨L,R,eq⟩:=List.mem_iff_append.mp hK
  have inRest (T:List V) (h:T∈L++R):T∈B:=by rw [eq];simp at h ⊢;grind
  obtain ⟨E,le,sub⟩:=coverBlocks A sym irr (L++R) (fun T h=>live T (inRest T h))
  have sum : blockBudget B=blockBudget (L++R)+K.length/2:=by rw [eq];simp [blockBudget];omega
  refine ⟨D++E,?_,by simp;omega⟩
  intro x
  by_cases fk:x∈F++K
  · obtain ⟨z,hz,adj⟩:=loc x fk
    exact ⟨z,List.mem_append_left _ hz,adj⟩
  have xf:x∉F:=fun h=>fk (List.mem_append_left _ h)
  have xk:x∉K:=fun h=>fk (List.mem_append_right _ h)
  obtain ⟨T,ht,xt⟩:=covers x xf
  have rest:T∈L++R:=by rw [eq] at ht;simp at ht ⊢;grind
  obtain ⟨z,hz,adj⟩:=sub T rest x xt
  exact ⟨z,List.mem_append_right _ hz,adj⟩

#print axioms tightSeparatorSuffices

-- In particular the exact surviving gap is independent of domination:
-- a counterexample to MO519804 must violate the following certificate-existence
-- statement for its maximum matching. No existence theorem is assumed here.
theorem allOrderReduction (A:V→V→Prop) (U:List V) (au:∀x,x∈U) (nd:U.Nodup)
    (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x) (tf:∀x y z,A x y→A y z→¬A z x)
    (conn:CutConnected A) (d:Nat) (hd:2≤d) (mind:∀x,d≤(neigh U A x).length)
    (size:3≤U.length):
    ∃M:List (Edge V),Mat A M ∧ (∀N,Mat A N→N.length≤M.length) ∧
      ((∃D:List V,Dom A D ∧ D.length+d≤M.length+2) ∨
      (2*M.length+2≤U.length ∧ (¬∃F B,BarrierData A F B M.length) ∧
      ∀u v,A u v→(d-1)*((neigh U A u).length+(neigh U A v).length-2*d)+2 ≤
              d*(U.length-2*M.length))) := by
  classical
  obtain ⟨M,ok,mx⟩:=maximum A U au
  refine ⟨M,ok,mx,?_⟩
  by_cases cert:∃F B,BarrierData A F B M.length
  · exact Or.inl (tightSeparatorSuffices A U au nd sym irr tf conn d hd mind size M ok cert)
  rcases deficiencyObstruction A U au nd sym irr tf d hd mind M ok size with win|⟨gap,edge⟩
  · exact Or.inl win
  · exact Or.inr ⟨gap,cert,edge⟩
#print axioms allOrderReduction


private theorem pointUnique (A:V→V→Prop) {M:List (Edge V)} (ok:Mat A M)
    (e f:Edge V) (he:e∈M) (hf:f∈M) (x:V)
    (xe:x=e.1 ∨ x=e.2) (xf:x=f.1 ∨ x=f.2) : f=e := by
  by_cases eq:f=e
  · exact eq
  obtain ⟨L,R,rfl⟩:=List.mem_iff_append.mp he
  obtain ⟨_,one,two⟩:=dropEdge L R e.1 e.2 ok
  have mem:f∈L++R:=by simp at hf ⊢;grind
  have usedx:x∈ends (L++R):=used.mpr ⟨f,mem,xf⟩
  grind

-- Align a maximum matching missing t with an arbitrary reference maximum.
-- All vertices covered by the reference, other than t, can be kept covered.
private theorem aligned (A:V→V→Prop) (irr:∀x,¬A x x) (m:Nat)
    (cap:∀N,Mat A N→N.length≤m) (M:List (Edge V)) (mat:Mat A M)
    (t:V) (miss:∃N,Mat A N ∧ N.length=m ∧ t∉ends N) :
    ∃N,Mat A N ∧ N.length=m ∧ t∉ends N ∧ ∀x∈ends M,x≠t→x∈ends N := by
  classical
  let common (N:List (Edge V)):= (N.filter fun e=>decide (e∈M)).length
  let P (i:Nat):=∃N,Mat A N ∧ N.length=m ∧ t∉ends N ∧ common N=i
  obtain ⟨N0,ok0,sz0,mis0⟩:=miss
  let Q (i:Nat):=i=0 ∨ P i
  obtain ⟨j,hj,_,bx⟩:=maxBound (P:=Q) m (Or.inl rfl)
  have bj (N:List (Edge V)) (sz:N.length=m) : common N≤m:=by
    dsimp [common];rw [←sz];apply List.length_filter_le
  have attain:P j:=by
    rcases hj with rfl|h
    · have lo:=bx _ (bj N0 sz0) (Or.inr ⟨N0,ok0,sz0,mis0,rfl⟩)
      exact ⟨N0,ok0,sz0,mis0,by omega⟩
    · exact h
  obtain ⟨N,ok,sz,mt,hj⟩:=attain
  refine ⟨N,ok,sz,mt,?_⟩
  intro x hx xt
  apply Classical.byContradiction
  intro nx
  obtain ⟨e,he,xe⟩:=used.mp hx
  have adj:=mat.2 e he
  have neq:e.1≠e.2:=by intro eq;rw [eq] at adj;exact irr _ adj
  have push (f:Edge V) (hf:f∈N) (meet: e.1=f.1 ∨ e.1=f.2 ∨ e.2=f.1 ∨ e.2=f.2)
      (free1:e.1∉ends N ∨ e.1=f.1 ∨ e.1=f.2)
      (free2:e.2∉ends N ∨ e.2=f.1 ∨ e.2=f.2) : False := by
    have en:e∉N:=fun en=>nx (used.mpr ⟨e,en,xe⟩)
    have fm:f∉M:=by
      intro fm
      have eq:f=e:=by
        rcases meet with h|h|h|h
        · exact pointUnique A mat e f he fm e.1 (Or.inl rfl) (Or.inl h)
        · exact pointUnique A mat e f he fm e.1 (Or.inl rfl) (Or.inr h)
        · exact pointUnique A mat e f he fm e.2 (Or.inr rfl) (Or.inl h)
        · exact pointUnique A mat e f he fm e.2 (Or.inr rfl) (Or.inr h)
      exact en (eq ▸ hf)
    have et:e.1≠t ∧ e.2≠t:=by
      have fa:f.1∈ends N:=used.mpr ⟨f,hf,Or.inl rfl⟩
      have fb:f.2∈ends N:=used.mpr ⟨f,hf,Or.inr rfl⟩
      grind
    obtain ⟨L,R,rfl⟩:=List.mem_iff_append.mp hf
    obtain ⟨rest,fa,fb⟩:=dropEdge L R f.1 f.2 ok
    have sub:ends (L++R)⊆ends (L++f::R):=by intro z hz;simp [ends] at *;grind
    have eh:Mat A (e::(L++R)):=augOne rest adj neq (by grind) (by grind)
    have sz':(e::(L++R)).length=m:=by simp at sz ⊢;omega
    have mt':t∉ends (e::(L++R)):=by
      intro mem
      change t∈e.1::e.2::ends (L++R) at mem
      simp at mem;grind
    have more:=bx _ (bj _ sz') (Or.inr ⟨_,eh,sz',mt',rfl⟩)
    simp [common,List.filter_append,he,fm] at more hj
    omega
  by_cases a:e.1∈ends N
  · obtain ⟨f,hf,pt⟩:=used.mp a
    have nf:e.2∉ends N:=by grind
    exact push f hf (by grind) (by grind) (Or.inl nf)
  by_cases b:e.2∈ends N
  · obtain ⟨f,hf,pt⟩:=used.mp b
    exact push f hf (by grind) (Or.inl a) (by grind)
  have h:=cap _ (augOne ok adj neq a b)
  simp at h;omega

-- For a fixed maximum M missing a and b, any exposable t can be
-- co-exposed with at least one of a,b. This makes non-coexposure transitive.
theorem twoMissExchange (A:V→V→Prop) (irr:∀x,¬A x x) (m:Nat)
    (cap:∀N,Mat A N→N.length≤m) (M:List (Edge V)) (mat:Mat A M) (sz:M.length=m)
    (a b t:V) (ab:a≠b) (ma:a∉ends M) (mb:b∉ends M)
    (tm:∃N,Mat A N ∧ N.length=m ∧ t∉ends N) :
    ∃N,Mat A N ∧ N.length=m ∧ t∉ends N ∧ (a∉ends N ∨ b∉ends N) := by
  classical
  obtain ⟨N,ok,nl,nt,inc⟩:=aligned A irr m cap M mat t tm
  refine ⟨N,ok,nl,nt,?_⟩
  by_cases aN:a∈ends N
  · right;intro bN
    let T:=minus (ends N) [a,b]
    have tl:T.length+2=(ends N).length:=lenMinus ok.1 (by simp [ab]) (by intro y hy;simp at hy;grind)
    have sub:ends M⊆t::T:=by
      intro x hx
      by_cases eq:x=t
      · simp [eq]
      · have h:x∈T:=(memMinus ..).mpr ⟨inc x hx eq,by simp;grind⟩
        simp [h]
    have le:=mat.1.length_le_of_subset sub
    rw [endSize,nl] at tl
    rw [endSize,sz,List.length_cons] at le
    omega
  · exact Or.inl aN
#print axioms twoMissExchange


private def away (A:V→V→Prop) (S:List V) (x y:V) := A x y ∧ x∉S ∧ y∉S

private theorem enlargedBound (A:V→V→Prop) (S:List V) (x:V) (N:List (Edge V)) :
    Mat (away A (x::S)) N ↔ Mat (away A S) N ∧ x∉ends N := by
  constructor
  · intro h
    refine ⟨⟨h.1,?_⟩,?_⟩
    · intro e he;have z:=h.2 e he;simp [away] at z ⊢;grind
    · intro m
      obtain ⟨e,he,t⟩:=used.mp m
      have z:=h.2 e he;simp [away] at z;grind
  · rintro ⟨h,miss⟩
    refine ⟨h.1,?_⟩
    intro e he
    have z:=h.2 e he
    have a:e.1∈ends N:=used.mpr ⟨e,he,Or.inl rfl⟩
    have b:e.2∈ends N:=used.mpr ⟨e,he,Or.inr rfl⟩
    simp [away] at z ⊢;grind

-- Delete a longest list F of vertices whose removal lowers the global
-- matching upper bound by their number. Every survivor is then exposable
-- by a residual maximum matching, with exact residual budget.
private theorem exposeResidual (A:V→V→Prop) (U:List V) (_au:∀x,x∈U) (_nd:U.Nodup)
    (m:Nat) (cap:∀N,Mat A N→N.length≤m) (sml:m<U.length) :
    ∃F:List V,F.Nodup ∧ F.length≤m ∧
      (∀N,Mat (away A F) N→N.length≤m-F.length) ∧
      (∀t,t∉F→∃N,Mat (away A F) N ∧ N.length=m-F.length ∧ t∉ends N) := by
  classical
  let good (F:List V):=F.Nodup ∧ ∀N,Mat (away A F) N→F.length+N.length≤m
  let P (i:Nat):=∃F:List V,good F ∧ F.length=i
  have p0:P 0:=by
    refine ⟨[],⟨by simp,?_⟩,rfl⟩
    intro N h
    simpa using cap N ⟨h.1,fun e he=>(h.2 e he).1⟩
  obtain ⟨j,⟨F,gf,sz⟩,_,bound⟩:=maxBound (P:=P) U.length p0
  have low:=gf.2 [] (by simp [Mat,ends])
  have lb:F.length≤m:=by simpa using low
  refine ⟨F,gf.1,lb,fun N h=>by have hh:=gf.2 N h;omega,?_⟩
  intro t tf
  apply Classical.byContradiction;intro fail
  have ng:good (t::F):=by
    refine ⟨List.nodup_cons.mpr ⟨tf,gf.1⟩,?_⟩
    intro N h
    obtain ⟨hm,nt⟩:=(enlargedBound ..).mp h
    have lim:=gf.2 _ hm
    have nope:N.length≠m-F.length:=fun eq=>fail ⟨N,hm,eq,nt⟩
    simp;omega
  have bad:=bound (j+1) (by omega) ⟨t::F,ng,by simp [sz]⟩
  omega

private def partN (W:List V) (Q:List (Edge V)):=by
  classical
  exact Q.filter fun e=>decide (e.1∈W)

private theorem decompClasses (A:V→V→Prop) (F K:List V) (N:List (Edge V))
    (sym:∀x y,A x y→A y x) (ok:Mat (away A F) N)
    (nk:K.Nodup) (outside:∀x∈K,x∉F) (live:∀x∈K,∃y∈K,A x y)
    (bound:∀x∈K,∀y,A x y→y∈K ∨ y∈F)
    (p:V→V→Prop) (pr:∀x∈K,p x x)
    (pt:∀x∈K,∀y∈K,∀z∈K,p x y→p y z→p x z)
    (ps:∀x∈K,∀y∈K,p x y→p y x)
    (pa:∀x∈K,∀y∈K,A x y→p x y)
    (pm:∀x∈K,∀y∈K,p x y→x∉ends N→y∉ends N→x=y) :
    ∃B:List (List V), blockBudget B≤(partN K N).length ∧
      (∀L∈B,L.Nodup ∧ (∀x∈L,x∉F) ∧ (∀x∈L,∃y∈L,A x y) ∧
         (∀x∈L,∀y,A x y→y∈L ∨ y∈F)) ∧ (∀x∈K,∃L∈B,x∈L) := by
  classical
  by_cases emp:K=[]
  · subst K;exact ⟨[],by simp [blockBudget],by simp,by simp⟩
  obtain ⟨a,ak⟩:∃a,a∈K:=by cases K with
    | nil=>contradiction
    | cons a T=>exact ⟨a,by simp⟩
  let L:=K.filter fun x=>decide (p a x)
  let T:=minus K L
  have ml (x:V):x∈L ↔ x∈K ∧ p a x:=by simp [L]
  have mt (x:V):x∈T ↔ x∈K ∧ x∉L:=memMinus .. 
  have al:a∈L:=(ml _).mpr ⟨ak,pr a ak⟩
  have nl:L.Nodup:=nk.sublist List.filter_sublist
  have sl:L⊆K:=fun x h=>((ml _).mp h).1
  have st:T⊆K:=fun x h=>((mt _).mp h).1
  have adjL (x:V) (xl:x∈L) (y:V) (xy:A x y) (yk:y∈K):y∈L:=
    (ml y).mpr ⟨yk,pt a ak x (sl xl) y yk ((ml x).mp xl).2 (pa x (sl xl) y yk xy)⟩
  have adjT (x:V) (xt:x∈T) (y:V) (xy:A x y) (yk:y∈K):y∈T:=
    (mt _).mpr ⟨yk,fun yl=>((mt _).mp xt).2 (adjL y yl x (sym _ _ xy) (st xt))⟩
  have sublive (W:List V) (sw:W⊆K) (cl:∀x∈W,∀y,A x y→y∈K→y∈W):
      (∀x∈W,∃y∈W,A x y) ∧ (∀x∈W,∀y,A x y→y∈W ∨ y∈F) := by
    constructor
    · intro x hx
      obtain ⟨y,yk,adj⟩:=live x (sw hx)
      exact ⟨y,cl x hx y adj yk,adj⟩
    · intro x hx y xy
      exact (bound x (sw hx) y xy).imp (cl x hx y xy) id
  have ll:=sublive L sl adjL
  have tt:=sublive T st adjT
  obtain ⟨B,budget,props,cover⟩:=decompClasses A F T N sym ok (ndMinus nk L) (fun x h=>outside x (st h))
    tt.1 tt.2 p (fun x h=>pr x (st h)) (fun x h y j z k=>pt x (st h) y (st j) z (st k))
    (fun x h y j=>ps x (st h) y (st j)) (fun x h y j=>pa x (st h) y (st j))
    (fun x h y j=>pm x (st h) y (st j))
  have splitN (Q:List (Edge V)): (partN L Q).length+(partN T Q).length=(partN K Q).length:=by
    induction Q with
    | nil=>rfl
    | cons e Q ih=>
      by_cases l:e.1∈L
      · have k:=sl l;have t:e.1∉T:=fun h=>((mt _).mp h).2 l
        simp [partN,l,k,t] at *;omega
      · by_cases k:e.1∈K
        · have t: e.1∈T := (mt _).mpr ⟨k,l⟩
          simp [partN,l,k,t] at *;omega
        · have t:e.1∉T:=fun h=>k (st h)
          simp [partN,l,k,t] at *;omega
  have covered (x:V) (xl:x∈L) (xe:x∈ends N):x∈ends (partN L N):=by
    obtain ⟨e,he,alt⟩:=used.mp xe
    have ae:=ok.2 e he
    have l:e.1∈L:=by
      rcases alt with rfl|rfl
      · exact xl
      · exact (ll.2 _ xl _ (sym _ _ ae.1)).resolve_right ae.2.1
    exact used.mpr ⟨e,List.mem_filter.mpr ⟨he,by simpa using l⟩,alt⟩
  have cc (x y:V) (xl:x∈L) (yl:y∈L):p x y:=
    pt x (sl xl) a ak y (sl yl) (ps a ak x (sl xl) ((ml x).mp xl).2) ((ml y).mp yl).2
  have halfL:L.length/2≤(partN L N).length:=by
    by_cases hole:∃x∈L,x∉ends N
    · obtain ⟨b,bl,bu⟩:=hole
      have sub:L⊆b::ends (partN L N):=by
        intro x xl
        by_cases xe:x∈ends N
        · simp [covered x xl xe]
        · have eq:=pm x (sl xl) b (sl bl) (cc x b xl bl) xe bu
          simp [eq]
      have h:=nl.length_le_of_subset sub
      rw [List.length_cons,endSize] at h;omega
    · have sub:L⊆ends (partN L N):=fun x xl=>covered x xl (Classical.byContradiction (fun h=>hole ⟨x,xl,h⟩))
      have h:=nl.length_le_of_subset sub
      rw [endSize] at h;omega
  refine ⟨L::B,?_,?_,?_⟩
  · change L.length/2+blockBudget B≤(partN K N).length
    change blockBudget B≤(partN T N).length at budget
    have :=splitN N;omega
  · intro W hw
    rcases List.mem_cons.mp hw with rfl|mem
    · exact ⟨nl,fun x h=>outside x (sl h),ll⟩
    · exact props W mem
  · intro x xk
    by_cases xl:x∈L
    · exact ⟨L,by simp,xl⟩
    obtain ⟨W,wb,xw⟩:=cover x ((mt _).mpr ⟨xk,xl⟩)
    exact ⟨W,by simp [wb],xw⟩
termination_by K.length
decreasing_by
  have h:=lenMinus nk nl sl
  have pos:=List.length_pos_iff.mpr (show L≠[] by intro e;simp [e] at al)
  change T.length+L.length=K.length at h
  change T.length<K.length
  omega


theorem barrierExists (A:V→V→Prop) (U:List V) (au:∀x,x∈U) (nd:U.Nodup)
    (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x) (conn:CutConnected A)
    (m:Nat) (cap:∀N,Mat A N→N.length≤m) (gap:2*m+2≤U.length) :
    ∃F B,BarrierData A F B m := by
  classical
  obtain ⟨F,nf,fl,cap0,ex⟩:=exposeResidual A U au nd m cap (by omega)
  let G:=away A F
  let r:=m-F.length
  have gi (x:V):¬G x x:=fun h=>irr x h.1
  obtain ⟨a0,oa⟩:∃x,x∉F:=by
    apply Classical.byContradiction;intro no
    have h:=nd.length_le_of_subset (l₂:=F) (fun x _=>Classical.byContradiction (fun b=>no ⟨x,b⟩))
    omega
  obtain ⟨N,ok,nr,_⟩:=ex a0 oa
  let co (x y:V):=∃M,Mat G M ∧ M.length=r ∧ x∉ends M ∧ y∉ends M
  let p (x y:V):=x=y ∨ ¬co x y
  have pr (x:V):p x x:=Or.inl rfl
  have ps (x y:V) (h:p x y):p y x:=by
    rcases h with eq|no
    · exact Or.inl eq.symm
    · exact Or.inr (fun ⟨M,h,j,b,a⟩=>no ⟨M,h,j,a,b⟩)
  have pt (x y z:V) (oy:y∉F) (xy:p x y) (yz:p y z):p x z:=by
    by_cases eq:x=z
    · exact Or.inl eq
    right;rintro ⟨M,hm,sz,ax,bz⟩
    rcases xy with rfl|no
    · exact yz.elim (fun e=>eq e) (fun fail=>fail ⟨M,hm,sz,ax,bz⟩)
    rcases yz with rfl|no'
    · exact no ⟨M,hm,sz,ax,bz⟩
    obtain ⟨J,hj,sj,yj,xz⟩:=twoMissExchange G gi r cap0 M hm sz x z y eq ax bz (ex y oy)
    rcases xz with h|h
    · exact no ⟨J,hj,sj,h,yj⟩
    · exact no' ⟨J,hj,sj,yj,h⟩
  have pa (x y:V) (h:G x y):p x y:=by
    right;rintro ⟨M,hm,sz,hx,hy⟩
    have le:=cap0 _ (augOne hm h (fun eq=>gi x (eq ▸ h)) hx hy)
    simp at le;dsimp [r] at sz;omega
  have pm (x y:V) (h:p x y) (hx:x∉ends N) (hy:y∉ends N):x=y:=
    h.resolve_right (fun no=>no ⟨N,ok,nr,hx,hy⟩)
  have non:F≠[]:=by
    intro ef
    have holes:=(lenMinus nd ok.1 (fun x _=>au x))
    let W:=minus U (ends N)
    change W.length+(ends N).length=U.length at holes
    rw [endSize,nr] at holes
    have lng:2≤W.length:=by simp [ef] at holes;omega
    obtain ⟨a,b,ab,am,bm⟩:∃a b,a≠b ∧ a∈W ∧ b∈W:=by
      have wn:W.Nodup:=ndMinus nd _
      cases e:W with
      | nil=>simp [e] at lng
      | cons a t=>
        cases t with
        | nil=>simp [e] at lng
        | cons b l=>
          have h:a≠b:=by simp [e,List.nodup_cons] at wn;grind
          exact ⟨a,b,h,by simp,by simp⟩
    let C:=U.filter fun x=>decide (p a x)
    have mc (x:V):x∈C ↔ p a x:=by simp [C,au]
    have be:b∉C:=fun h=>ab (pm a b ((mc _).mp h) ((memMinus ..).mp am).2 ((memMinus ..).mp bm).2)
    obtain ⟨u,uc,v,vc,uv⟩:=conn C ⟨a,(mc _).mpr (pr _)⟩ ⟨b,be⟩
    have gf:G u v:=⟨uv,by simp [ef],by simp [ef]⟩
    exact vc ((mc _).mpr (pt a u v (by simp [ef]) ((mc _).mp uc) (pa u v gf)))
  let K:=U.filter fun x=>decide (x∉F ∧ ∃y,y∉F ∧ A x y)
  have mk (x:V):x∈K ↔ x∉F ∧ ∃y,y∉F ∧ A x y:=by simp [K,au]
  have out (x:V) (h:x∈K):x∉F:=((mk _).mp h).1
  have live (x:V) (h:x∈K):∃y∈K,A x y:=by
    obtain ⟨xf,y,yf,xy⟩:=(mk _).mp h
    exact ⟨y,(mk y).mpr ⟨yf,x,xf,sym _ _ xy⟩,xy⟩
  have bd (x:V) (h:x∈K) (y:V) (xy:A x y):y∈K ∨ y∈F:=by
    by_cases yf:y∈F
    · exact Or.inr yf
    · exact Or.inl ((mk _).mpr ⟨yf,x,out x h,sym _ _ xy⟩)
  obtain ⟨B,le,props,cover⟩:=decompClasses A F K N sym ok (nd.sublist List.filter_sublist) out live bd
    p (fun x _=>pr x) (fun x _ y h z _=>pt x y z (out _ h)) (fun x _ y _=>ps x y)
    (fun x h y j a=>pa x y ⟨a,out _ h,out _ j⟩) (fun x _ y _=>pm x y)
  have cb:blockBudget B≤N.length:=Nat.le_trans le (by unfold partN;apply List.length_filter_le)
  refine ⟨F,B,nf,non,by omega,props,?_⟩
  intro x xf none y xy
  by_cases yf:y∈F
  · exact yf
  · exact False.elim (none (cover x ((mk x).mpr ⟨xf,y,yf,xy⟩)))
#print axioms barrierExists

theorem mo519804 (A:V→V→Prop) (U:List V) (au:∀x,x∈U) (nd:U.Nodup)
    (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x) (tf:∀x y z,A x y→A y z→¬A z x)
    (conn:CutConnected A) (d:Nat) (mind:∀x,d≤(neigh U A x).length) (size:3≤U.length):
    ∃(D:List V)(M:List (Edge V)),Dom A D ∧ Mat A M ∧ D.length+d≤M.length+2 := by
  by_cases hd:2≤d
  · obtain ⟨M,hm,mx,alt⟩:=allOrderReduction A U au nd sym irr tf conn d hd mind size
    rcases alt with ⟨D,dom,sz⟩|⟨gap,no,_⟩
    · exact ⟨D,M,dom,hm,sz⟩
    · exact False.elim (no (barrierExists A U au nd sym irr conn _ mx gap))
  · have liv (x:V):∃y,A x y:=by
      have other:∃y,y∉[x]:=by
        apply Classical.byContradiction;intro no
        have h:=nd.length_le_of_subset (l₂:=[x]) (fun y _=>Classical.byContradiction (fun k=>no ⟨y,k⟩))
        simp at h;omega
      obtain ⟨u,hu,v,_,adj⟩:=conn [x] ⟨x,by simp⟩ other
      simp at hu;exact ⟨v,hu ▸ adj⟩
    obtain ⟨D,M,dom,hm,eq⟩:=one_per_edge A sym irr liv U au
    exact ⟨D,M,dom,hm,by omega⟩
#print axioms mo519804


-- Explicit simultaneous minimizer and maximizer. Writing γ + δ ≤ ν + 2
-- avoids truncated Nat subtraction and is the usual integer inequality.
theorem mo519804_extrema (A:V→V→Prop) (U:List V) (au:∀x,x∈U) (nd:U.Nodup)
    (sym:∀x y,A x y→A y x) (irr:∀x,¬A x x) (tf:∀x y z,A x y→A y z→¬A z x)
    (conn:CutConnected A) (d:Nat) (mind:∀x,d≤(neigh U A x).length) (size:3≤U.length):
    ∃(D:List V)(M:List (Edge V)),Dom A D ∧ (∀E,Dom A E→D.length≤E.length) ∧
      Mat A M ∧ (∀N,Mat A N→N.length≤M.length) ∧ D.length+d≤M.length+2 := by
  classical
  obtain ⟨W,Q,dom,ok,sz⟩:=mo519804 A U au nd sym irr tf conn d mind size
  obtain ⟨M,mat,mx⟩:=maximum A U au
  let P (k:Nat):=∃E:List V,Dom A E ∧ E.length+k=W.length
  have p0:P 0:=⟨W,dom,by omega⟩
  obtain ⟨j,⟨D,dd,dj⟩,_,bx⟩:=maxBound (P:=P) W.length p0
  refine ⟨D,M,dd,?_,mat,mx,by have h:=mx Q ok;omega⟩
  intro E he
  by_cases h:E.length≤W.length
  · have cert:P (W.length-E.length):=⟨E,he,by omega⟩
    have :=bx _ (Nat.sub_le ..) cert
    omega
  · omega
#print axioms mo519804_extrema

end
end DomMatching
