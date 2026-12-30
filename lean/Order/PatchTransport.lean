import Order.PermutedPath
import Order.StepLength
import Order.PinnedElliptic
import Order.ChartAngle

/-! In a neighbourhood of the support of a displacement, translating a
spoke first by v, then by w-v, gives the same spoke and physical offset
as translating by w. There is no global flatness assumption. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {f : Fans b p y l}
  (g : MovingFrame f) {N : ℕ} {I : Finset (Fin b.free)}

def FlatAt (N : ℕ) (s : Spoke b) :=
  ∀ v w, hex v ≤ N → hex w ≤ N →
    move g (w-v) (move g v s) = move g w s ∧
    offset g (move g v s) (w-v) = offset g s w - offset g s v

def Fitted (N : ℕ) (δ : ℝ) (s : Spoke b) (θ : ℝ) :=
  ∀ v, hex v ≤ N → ‖rotP θ (offset g s v) - triPoint l v‖ ≤ δ

def Active (I : Finset (Fin b.free)) (X : Spoke b → Plane) :=
  ∀ s : Spoke b, s.1 ∉ I → X s = 0

def field (θ : Spoke b → ℝ) (X : Spoke b → Plane) (s : Spoke b) (v : Lattice) :=
  rotP (θ s) (X (move g v s))

def locations (I : Finset (Fin b.free)) (N : ℕ) (θ : Spoke b → ℝ)
    (s : Spoke b) (v : Lattice) :=
  if closeSite N p y l I s.1 then rotP (θ s) (offset g s v) else triPoint l v

def idealSites (b : Record) (l : ℝ) (_ : Spoke b) := triPoint l

lemma reindex (hl : 0 < l)
    (flat : ∀ s : Spoke b, closeSite N p y l I s.1 → FlatAt g N s)
    (θ : Spoke b → ℝ) (X : Spoke b → Plane) (act : Active I X) (Z : Spoke b → Patch)
    (shift : ∀ s : Spoke b, ∀ v w, hex v ≤ N → hex w ≤ N →
      closeSite N p y l I s.1 → closeSite N p y l I (move g v s).1 →
      Z (move g v s) (w-v) - Z (move g v s) 0 =
        rotP (θ (move g v s)-θ s) (Z s w - Z s v)) :
    Consistent N Z (field g θ X) := by
  intro v w hv hw F hF
  unfold sumPair
  conv_rhs => rw [← Equiv.sum_comp (move g v)]
  refine sum_congr rfl fun s _ => ?_
  by_cases touch : (move g v s).1 ∈ I ∨ (move g w s).1 ∈ I ∨ (move g (w-v) (move g v s)).1 ∈ I
  · obtain ⟨near,near'⟩ := both_close g hl I s hv hw touch
    have eq := (flat s near v w hv hw).1
    have tr (x : Plane) : rotP (θ (move g v s)-θ s) (rotP (θ s) x) =
        rotP (θ (move g v s)) x := by rw [← turn_comp,sub_add_cancel]
    simp only [field,move_zero,eq,shift s v w hv hw near near',← tr]
    exact (hF.2 _ _ _ _).symm
  push Not at touch
  simp only [field,move_zero,act _ touch.1,act _ touch.2.1,act _ touch.2.2,map_zero,hF.1]

lemma physical (hl : 0 < l)
    (flat : ∀ s : Spoke b, closeSite N p y l I s.1 → FlatAt g N s)
    (θ : Spoke b → ℝ) (X : Spoke b → Plane) (act : Active I X) :
    Consistent N (locations g I N θ) (field g θ X) := by
  refine reindex g hl flat θ X act _ ?_
  intro s v w hv hw near near'
  simp only [locations,ite_eq_left near,ite_eq_left near',offset_zero,map_zero,sub_zero,← map_sub,
    (flat s near v w hv hw).2,← turn_comp,sub_add_cancel]

lemma intrinsic (hl : 0 < l)
    (flat : ∀ s : Spoke b, closeSite N p y l I s.1 → FlatAt g N s)
    (X : Spoke b → Plane) (act : Active I X) :
    Consistent N (idealSites b l) (field g 0 X) := by
  refine reindex g hl flat _ X act _ ?_
  intro s v w _ _ _ _
  simp [idealSites,triPoint_zero,turn_zero,← triPoint_sub]

end Orient.Vib.Pinned
