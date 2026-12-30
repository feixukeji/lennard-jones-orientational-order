import Order.CompareLayer

noncomputable section
open LJ Real Filter Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

def pairShift (a : Params) (l : ℝ) (v : Lattice) (h q : Patch) :=
  fderiv ℝ (Mod.pairJoint a) (triPoint l v,q v) (h v,0)

def pairWeight (v : Lattice) (q : Patch) := ‖q v‖^2 / ‖pt v‖^2

theorem pair_pricing (w : Window) :
    ∃ B > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ v : Lattice, v ≠ 0 →
    ∀ h : Patch, ∀ D ≥ (0:ℝ), ‖h v‖ ≤ D → ∀ q : Patch,
    let W := B/‖pt v‖^6
    |pairShift a l v h q| ≤ W*D*pairWeight v q ∧
    ∀ q' : Patch, ∀ g ≥ (0:ℝ), ‖q v-q' v‖^2 ≤ g →
      |pairShift a l v h q - pairShift a l v h q'| ≤
        W*(D^2*(pairWeight v q+pairWeight v q')+g) := by
  obtain ⟨A,ha,direction⟩ := Mod.pair_direction w (base_pos w)
  let d := baseLength w
  have dp : 0 < d := base_pos w
  refine ⟨4*A/d^9,by positivity,?_⟩
  filter_upwards [direction,half_margin w] with a est half
  intro l mem v hv h D hd size q W
  rw [half.1] at mem
  have low : d ≤ l := by unfold d; linarith only [base_le mem,base_pos w]
  let M := ‖pt v‖
  let R := d*M
  have one : 1 ≤ M := Mod.tri_le hv 1
  have mp := zero_lt_one.trans_le one
  have rp : 0 < R := mul_pos dp mp
  have len : R ≤ ‖triPoint l v‖ := by
    rw [pt_scale,norm_smul,Real.norm_of_nonneg (dp.le.trans low)]
    exact mul_le_mul_of_nonneg_right low mp.le
  have step := est R (le_mul_of_one_le_right dp.le one) (triPoint l v) (h v)
  let P := A/d^9/M^6
  have pp : 0 < P := by unfold P; positivity
  have scale : W = 4*P := by unfold W P M; ring
  have coeff : A/R^8*(‖h v‖/R) ≤ P*(D/M^2) := by
    calc
      _ ≤ A/R^8*(D/R) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right size rp.le) (by positivity)
      _ = P*(D/M^2)/M := by unfold P R; field_simp
      _ ≤ _ := div_le_self (by positivity) one
  constructor
  · have val := (step (q v) 0 len).1
    rw [← mul_assoc] at val
    refine val.trans ((mul_le_mul_of_nonneg_right coeff (sq_nonneg _)).trans ?_)
    calc
      _ = P*D*pairWeight v q := by unfold pairWeight M; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show P ≤ W by rw [scale]; linarith only [pp]) hd) (by unfold pairWeight; positivity)
  intro q' g hg gap
  have diff := (step (q' v) (q v-q' v) len).2
  rw [add_sub_cancel,← mul_assoc (A/R^8)] at diff
  have rate : A/R^8*(‖h v‖/R) ≤ P*(D/M) :=
    coeff.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hd mp
      (le_self_pow₀ one (by decide : (2:ℕ) ≠ 0))) pp.le)
  have tri : ‖q' v‖+‖q v-q' v‖ ≤ ‖q v‖+2*‖q' v‖ := by
    linarith only [norm_sub_le (q v) (q' v)]
  let x (p : Patch) := D*(‖p v‖/M)
  have sq (p : Patch) : (x p)^2 = D^2*pairWeight v p := by
    simp only [x,pairWeight,M,mul_pow,div_pow]
  have young : (x q+2*x q')*‖q v-q' v‖ ≤ 4*(D^2*(pairWeight v q+pairWeight v q')+g) := by
    rw [mul_add (D^2),← sq q,← sq q']
    linarith only [sq_nonneg (x q-‖q v-q' v‖),sq_nonneg (x q'-‖q v-q' v‖),
      sq_nonneg (x q),sq_nonneg (x q'),gap,hg]
  refine diff.trans ?_
  calc
    _ ≤ P*(D/M)*(‖q v‖+2*‖q' v‖)*‖q v-q' v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul rate tri (by positivity) (by positivity))
        (norm_nonneg _)
    _ = P*((x q+2*x q')*‖q v-q' v‖) := by unfold x; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left young pp.le).trans_eq (by rw [scale]; ring)

end Orient.Vib.Pinned.Net
