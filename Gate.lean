import Rows
open Rows Sun644
namespace Certs
def Gate (r : Int) (a b : Nat) := ∀ s i : Nat, a ≤ s → s < b →
    0<256*i+s → 256*i+s≤bound r → Represented (256*i+s:Nat) r
theorem single {r : Int} {s : Nat}
    (h : ∀ i : Nat, 0<256*i+s → 256*i+s≤bound r → Represented (256*i+s:Nat) r) :
    Gate r s (s+1) := by
  intro u i hu hv
  have e : u=s := by omega
  subst u; exact h i
theorem joinG {r : Int} {a b c : Nat} (l : Gate r a b) (h : Gate r b c) : Gate r a c := by
  intro s i hs ht
  by_cases hx : s<b
  · exact l _ _ hs hx
  · exact h _ _ (by omega) ht
theorem applyG {r n : Int} (h : Gate r 0 256) (hn : 0<n) (hb : n≤bound r) :
    Represented n r := by
  let v := n.toNat
  have e : ((256*(v/256)+v%256:Nat):Int)=n := by dsimp [v]; omega
  rw [←e]
  exact h (v%256) (v/256) (by omega) (by omega) (by omega) (by omega)
end Certs

