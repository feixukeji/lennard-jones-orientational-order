import SunHu.DefTree
import SunHu.Specification

/-! §4.2 and §5.3. A prefix-coded domain for the fixed coordinates.
The measure of all unordered configurations in the allowed cells is
exactly exp(area), so imposing nonempty cells can only decrease it. -/
open LJ LJ.Local MeasureTheory Real Finset Metric
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Defect

def blank : Config := ⟨∅,fun _ => Set.finite_empty.subset Set.inter_subset_left⟩

def unordered (D : Set Plane) : Measure Config :=
  Measure.sum (fun k : ℕ => (k.factorial:ℝ≥0∞)⁻¹ •
    (volume.restrict (Set.univ.pi fun _ : Fin k => D)).map (fun x => blank.add x))

theorem unordered_mass {D : Set Plane} (v : volume D ≠ ⊤) :
    unordered D Set.univ = ENNReal.ofReal (exp (volume.real D)) := by
  have t : HasSum (fun k : ℕ => (volume.real D)^k/(k.factorial:ℝ)) (exp (volume.real D)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  rw [unordered,Measure.sum_apply _ MeasurableSet.univ,←t.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) t.summable]
  apply tsum_congr
  intro k
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (Spec.add_section blank k)
    MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ,volume_pi_pi,
    prod_const,card_univ,Fintype.card_fin,div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow measureReal_nonneg,measureReal_def,ENNReal.ofReal_toReal v]

theorem unordered_finite {D : Set Plane} (v : volume D ≠ ⊤) :
    IsFiniteMeasure (unordered D) := by
  rw [isFiniteMeasure_iff,unordered_mass v]
  exact ENNReal.ofReal_lt_top

variable {L : Type*} [Fintype L]
open SunHu.Defect.Tree

def region (c : Cell → Plane) (r : ℝ) (A : Finset Cell) :=
  ⋃ x ∈ A, closedBall (c x) r

theorem region_finite (c : Cell → Plane) (r : ℝ) (A : Finset Cell) :
    volume (region c r A) ≠ ⊤ := ne_top_of_le_ne_top
  (ENNReal.sum_ne_top.mpr (fun _ _ => measure_closedBall_lt_top.ne))
  (measure_biUnion_finset_le A (fun x => closedBall (c x) r))

theorem region_size (c : Cell → Plane) {r : ℝ} (rp : 0 ≤ r) (A : Finset Cell) :
    volume.real (region c r A) ≤ (A.card:ℝ)*(r^2*π) := by
  apply (measureReal_biUnion_finset_le A (fun x => closedBall (c x) r)).trans
  simp only [closed_area _ rp,sum_const,nsmul_eq_mul,le_refl]

def fixedDomain (n : ℕ) (address : L → Finset Cell) (inj : Function.Injective address)
    (valid : ∀ i, Valid n (address i)) (c : Cell → Plane) {r : ℝ} (rp : 0 ≤ r) :
    Domain L Config where
  code := family n address inj valid
  volume := fun i => unordered (region c r (address i))
  finite := fun _ => unordered_finite (region_finite _ _ _)
  fee := fun i => (address i).card*(r^2*π)
  allowance i := by
    rw [measureReal_def,unordered_mass (region_finite _ _ _),
      ENNReal.toReal_ofReal (exp_pos _).le]
    exact exp_le_exp.mpr (region_size c rp _)

theorem domain_price {Γ : AddSubgroup Plane} {M : ℝ} (T : Lattice Γ M)
    (n : ℕ) (address : L → Finset Cell) (inj : Function.Injective address)
    (v : ∀ i, Valid n (address i)) (c : Cell → Plane) {r : ℝ} (rp : 0 ≤ r)
    (K : Finset (Plane ⧸ Γ)) (i : L) (e : address i = label T n K) :
    (fixedDomain n address inj v c rp).price i ≤
      (1+4*Geometry.cells K (T.cells n) n)*log 2 + K.card*(r^2*π) := by
  change ((encode n (address i)).length:ℝ)*log 2+
    (address i).card*(r^2*π) ≤ _
  rw [e]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (code_length _ _ _) (log_nonneg (by norm_num))
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)


namespace Lattice
variable {Γ : AddSubgroup Plane} {M : ℝ} (T : Lattice Γ M)

def repr (x : Plane ⧸ Γ) := T.point (T.coord x).1 (T.coord x).2
def root (n : ℕ) (p : Cell) :=
  T.map (M/Lattice.bins n 0*p.1,M/Lattice.bins n 0*p.2)

theorem repr_mk (x : Plane ⧸ Γ) : (T.repr x : Plane ⧸ Γ) = x :=
  (T.rep x).choose_spec.2.2

theorem repr_close {n : ℕ} (h : M ≤ 2^n) (x : Plane ⧸ Γ) :
    dist (T.repr x) (T.root n (tileIndex T n 0 x)) ≤ 2 := by
  let k := bins n 0
  have kp : 0 < k := by unfold k bins; positivity
  have l : M ≤ (k:ℝ) := by simpa [k,bins] using h
  have a : 0 < (k:ℝ) := by exact_mod_cast kp
  have mp := T.mp
  have coord_bound (v) (m : v ∈ Set.Ico (0:ℝ) 1) :
      |M*v - M/k*(index kp v m).val| ≤ 1 := by
    have d : (↑(index kp v m).val:ℝ) ≤ k*v := Nat.floor_le (mul_nonneg a.le m.1)
    have e : k*v < (↑(index kp v m).val:ℝ)+1 := Nat.lt_floor_add_one _
    rw [abs_le,div_mul_eq_mul_div]
    constructor
    · field_simp
      nlinarith [mul_le_mul_of_nonneg_left d mp.le]
    · field_simp
      nlinarith [mul_lt_mul_of_pos_left e mp]
  rw [dist_eq_norm,repr,point,root,←map_sub]
  apply (T.upper _).trans
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right zero_le_two
    (max_le (coord_bound _ (T.rep x).choose_spec.1)
      (coord_bound _ (T.rep x).choose_spec.2.1))

/-- Every lift of a fixed point in the canonical period lies in the
physical domain generated by its code. -/
theorem fixed_lifts {n : ℕ} (h : M ≤ 2^n) (K : Finset (Plane ⧸ Γ))
    {l : ℝ} (p : 0 < l) (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (x : Plane ⧸ Γ) (hx : x ∈ K) :
    l • Q (T.repr x) ∈ region (fun a => l • Q (T.root n a)) (2*l) (label T n K) := by
  apply Set.mem_iUnion.mpr
  refine ⟨tileIndex T n 0 x,Set.mem_iUnion.mpr ⟨mem_image_of_mem _ hx,?_⟩⟩
  rw [mem_closedBall,dist_smul₀,Real.norm_eq_abs,abs_of_pos p,Q.dist_map,mul_comm]
  exact mul_le_mul_of_nonneg_right (T.repr_close h x) p.le

end Lattice

end SunHu.Defect
