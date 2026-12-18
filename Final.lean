import G1
import G3
open Sun644 Rows
namespace Certs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
theorem minimal {n r : Int} (hr : r=1 ∨ r=3) (hn : 0<n) (hb : n<7654105) : Represented n r := by
  rcases hr with h | h <;> subst r
  · exact applyG all1 hn (by change n ≤ (7654105:Int); omega)
  · exact applyG all3 hn (by change n ≤ (7654104:Int); omega)
theorem endpoint : Represented 7654105 1 := ⟨0,0,1564,-1067,by decide⟩
#print axioms minimal
#print axioms endpoint
end Certs
