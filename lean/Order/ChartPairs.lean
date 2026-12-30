import Order.RouteGeometry
import Orient.Vib.Mod.Periodic

/-! Translation of a pair of samples in a family of local charts.
The charts need not form a global translation action. Values at pins
are zero, so pairs with two pinned ends disappear from every sum. -/
noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned
open Concrete

variable {ι : Type} [Fintype ι]

def Covariant (F : Plane → Plane → Plane → ℝ) :=
  (∀ z, F z 0 0 = 0) ∧ ∀ t z x y, F (rotP t z) (rotP t x) (rotP t y) = F z x y

def sumPair (Z X : ι → Patch) (F : Plane → Plane → Plane → ℝ) (v w : Lattice) :=
  ∑ i, F (Z i w-Z i v) (X i v) (X i w)

def Consistent (N : ℕ) (Z X : ι → Patch) :=
  ∀ v w : Lattice, hex v ≤ N → hex w ≤ N →
    ∀ F, Covariant F → sumPair Z X F v w = sumPair Z X F 0 (w-v)

def edge (X : ι → Patch) (v : Lattice) (i : ι) := X i v-X i 0
def grad (X : ι → Patch) (v : Lattice) := ∑ i, ‖edge X v i‖^2
def nearest (X : ι → Patch) := orbit (grad X) e
def area (X : ι → Patch) (v : Lattice) := ∑ i, Local.cross (X i 0) (X i v)
def spring (z v : Plane) (m n : ℝ) :=
  deriv (deriv (fun t : ℝ => Gen.V m n ‖z+t • v‖)) 0
def form (Z X : ι → Patch) (m n : ℝ) (v : Lattice) :=
  ∑ i, spring (edge Z v i) (edge X v i) m n

lemma spring_covariant (m n : ℝ) : Covariant (fun z x y => spring z (y-x) m n) := by
  refine ⟨fun z => ?_,fun t z x y => ?_⟩
  · simp [spring]
  simp only [spring,← map_sub,← map_smul,← map_add,LinearIsometryEquiv.norm_map]

lemma norm_covariant : Covariant (fun _ x y => ‖y-x‖^2) :=
  ⟨by simp,by simp [← map_sub]⟩

lemma wedge_covariant : Covariant (fun _ => Local.cross) :=
  ⟨by simp [Local.cross],fun t _ x y => Rigid.rot_cross t x y⟩

lemma hex_R (v : Lattice) : hex (R v) = hex v := by
  simp only [R,hex,rad]; omega

lemma hex_neg (v : Lattice) : hex (-v) = hex v := by
  simp only [hex,rad,Prod.fst_neg,Prod.snd_neg]; omega

lemma hex_side {j h : ℕ} (hj : j ≤ h) : hex (side h j) = h := by
  simp only [side,hex,rad]; omega

lemma grad_nn (X : ι → Patch) (v) : 0 ≤ grad X v := sum_nonneg fun _ _ => sq_nonneg _
lemma orbit_nn (X : ι → Patch) (v) : 0 ≤ orbit (grad X) v :=
  add_nonneg (add_nonneg (grad_nn _ _) (grad_nn _ _)) (grad_nn _ _)

namespace Consistent
variable {N : ℕ} {Z X : ι → Patch} (h : Consistent N Z X)
include h

lemma grad_neg {v} (m : hex v ≤ N) : grad X (-v) = grad X v := by
  have s := h v 0 m (Nat.zero_le N) _ norm_covariant
  rw [zero_sub] at s
  refine s.symm.trans ?_
  exact sum_congr rfl fun _ _ => congrArg (· ^ 2) (norm_sub_rev ..)

lemma area_neg {v} (m : hex v ≤ N) : area X (-v) = -area X v := by
  have s := h v 0 m (Nat.zero_le N) _ wedge_covariant
  rw [zero_sub] at s
  unfold area
  rw [← sum_neg_distrib]
  refine s.symm.trans ?_
  exact sum_congr rfl fun _ _ => by simp only [Local.cross]; ring

lemma form_neg {v} (m : hex v ≤ N) (a b : ℝ) : form Z X a b (-v) = form Z X a b v := by
  have s := h v 0 m (Nat.zero_le N) _ (spring_covariant a b)
  rw [zero_sub] at s
  refine s.symm.trans ?_
  refine sum_congr rfl fun i _ => ?_
  simp only [edge,spring,show Z i 0-Z i v = -(Z i v-Z i 0) by abel,
    show X i 0-X i v = -(X i v-X i 0) by abel,smul_neg,← neg_add,norm_neg]

lemma cut_even (m n : ℝ) {s : ℝ} (hs : 2*⌈2*s⌉₊ ≤ N)
    (v) : cut s (form Z X m n) (-v) = cut s (form Z X m n) v := by
  simp only [cut,pt_neg,norm_neg]
  split
  · rename_i r
    apply h.form_neg _ m n
    apply le_trans _ hs
    have e : (hex v:ℝ) ≤ 2*⌈2*s⌉₊ := by
      linarith [route_length v,Nat.le_ceil (2*s),norm_nonneg (pt v)]
    exact_mod_cast e
  rfl

end Consistent
end Orient.Vib.Pinned
