import Order.VolumeSourceTail
import Orient.Thin.Window

/-! Place the same inner disc in either period. The change of variables
uses the isometry first and the period fold second. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume.Source
open Concrete Thin

variable {a : Params} {j : ℕ} {D : Disc} {x u : Plane} {p : Period}

lemma near_nn (a : Params) (j : ℕ) : 0 ≤ nearRadius a j := by
  have := Swap.K_large a
  unfold nearRadius
  positivity

def depth (D : Disc) (x : Plane) := 1 + D.R - ‖x-D.z‖

lemma depth_one (hx : x ∈ Metric.closedBall D.z D.R) : 1 ≤ depth D x := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  unfold depth
  linarith

lemma weight_le (hx : x ∈ Metric.closedBall D.z D.R) :
    weight D x ≤ 2/(depth D x)^4 := by
  have dp := zero_lt_one.trans_le (depth_one hx)
  rw [weight, show (2:ℝ) = 1+1 by norm_num, add_div]
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ dp.le (sub_le_sub (add_le_add le_rfl D.nested) le_rfl) _))

lemma weight_nn (D : Disc) (x : Plane) : 0 ≤ weight D x := by
  unfold weight
  positivity

lemma depth_le_weight (D : Disc) (x : Plane) : 1/(depth D x)^4 ≤ weight D x :=
  le_add_of_nonneg_right (by positivity)

lemma common_sub (a : Params) (j : ℕ) (D : Disc) :
    common a j D ⊆ Metric.closedBall D.z D.R :=
  Metric.closedBall_subset_closedBall (sub_le_self _ (mul_nonneg (by norm_num) (near_nn a j)))

lemma common_meas (a : Params) (j : ℕ) (D : Disc) : MeasurableSet (common a j D) :=
  measurableSet_closedBall

lemma common_fin (a : Params) (j : ℕ) (D : Disc) : volume (common a j D) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

lemma disc_area (x : Plane) {b : ℝ} (hb : 0 ≤ b) :
    volume.real (Metric.closedBall x b) = b^2 * Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal Real.pi_pos.le]

def inside (a : Params) (j : ℕ) (D : Disc) (e : Plane ≃ᵢ Plane) :=
  e '' common a j D

def outside (a : Params) (j : ℕ) (D : Disc) (e : Plane ≃ᵢ Plane) (p : Period) :=
  p.domain \ p.fold '' inside a j D e

lemma inside_meas (a : Params) (j : ℕ) (D : Disc) (e : Plane ≃ᵢ Plane) :
    MeasurableSet (inside a j D e) :=
  e.toHomeomorph.measurableEmbedding.measurableSet_image' (common_meas a j D)

lemma outside_meas (a : Params) (j : ℕ) (D : Disc) (e : Plane ≃ᵢ Plane) (p : Period) :
    MeasurableSet (outside a j D e p) :=
  p.domain_measurable.diff (p.measurable_image (inside_meas ..))

lemma inside_small (a : Params) (j : ℕ) (hp : 8*D.R ≤ p.L) (e : Plane ≃ᵢ Plane) :
    p.SmallWindow (inside a j D e) := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [← dist_eq_norm, e.dist_eq]
  have l := Metric.mem_closedBall.mp (common_sub a j D hv)
  have r := Metric.mem_closedBall.mp (common_sub a j D hw)
  exact (dist_triangle_right v w D.z).trans_lt (by linarith [p.pos])

lemma split (a : Params) (j : ℕ) (hp : 8*D.R ≤ p.L) (e : Plane ≃ᵢ Plane)
    {f : Plane → ℝ} (hf : IntegrableOn f p.domain) :
    IntegrableOn (fun u => f (p.wrap (e u))) (common a j D) ∧
    (∫ z in p.domain, f z) = (∫ u in common a j D, f (p.wrap (e u))) +
      ∫ z in outside a j D e p, f z := by
  have m := inside_meas a j D e
  obtain ⟨hi, eq⟩ := folded p m (inside_small a j hp e) hf
  have sub : p.fold '' inside a j D e ⊆ p.domain := by
    rintro _ ⟨y, _, rfl⟩
    exact p.fold_mem y
  have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  simp only [wrap_fold]
  refine ⟨((iso_volume e).restrict_image_emb emb (common a j D)).integrable_comp_of_integrable hi, ?_⟩
  unfold outside
  rw [setIntegral_sdiff (p.measurable_image m) hf sub, eq, inside,
    (iso_volume e).setIntegral_image_emb emb, add_sub_cancel]

-- When the marked site is deep, the whole cutoff disc is folded into
-- the comparison region. Every point outside is at least half a depth away.
lemma far (e : Plane ≃ᵢ Plane) (deep : 4*nearRadius a j ≤ D.R - ‖x-D.z‖)
    (hu : u ∉ inside a j D e) :
    2*nearRadius a j < ‖e x-u‖ ∧ depth D x ≤ 2*(1+‖e x-u‖) := by
  rw [inside, common, e.image_closedBall, Metric.mem_closedBall, not_le] at hu
  have tri := dist_triangle u (e x) (e D.z)
  rw [dist_comm u (e x), e.dist_eq, dist_eq_norm (e x) u, dist_eq_norm x D.z] at tri
  unfold depth
  constructor <;> linarith

lemma not_close (e : Plane ≃ᵢ Plane) (deep : 4*nearRadius a j ≤ D.R - ‖x-D.z‖)
    {z : Plane} (hz : z ∈ outside a j D e p) :
    ¬ Swap.Close p (p.wrap (e x)) (2*nearRadius a j) z := by
  rintro ⟨v,hv⟩
  obtain ⟨w, hw⟩ := (p.wrap_spec (e x)).2
  let u := z + p.shift (v+w)
  have hu : u ∉ inside a j D e :=
    fun h => hz.2 ⟨u,h,(p.fold_add z (v+w)).trans (p.fold_id hz.1)⟩
  apply (far e deep hu).1.not_ge
  rw [norm_sub_rev, show u - e x = z + p.shift v - p.wrap (e x) by
    unfold u
    rw [p.shift_add, ← add_assoc]
    conv_lhs => rw [hw]
    abel]
  exact hv

end Orient.Evo.Volume.Source
