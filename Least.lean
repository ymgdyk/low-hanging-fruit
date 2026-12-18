import Final
open Sun644 Certs
theorem leastFailure :
    (¬ Represented 7654105 3) ∧ Represented 7654105 1 ∧
    (∀ n r : Int, 0<n → n<7654105 → (r=1 ∨ r=3) → Represented n r) :=
  ⟨witness, endpoint, fun _ _ hp hb hr => minimal hr hp hb⟩
#print axioms leastFailure

