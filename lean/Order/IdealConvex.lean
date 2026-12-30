import Orient.Vib.Mod.Model
import Orient.Vib.Pin
import Orient.Swap.Wall

/-! The actual extended-real wall energy. The midpoint bound holds
after removing any chosen occurrences, including repeated contrasts. -/
noncomputable section
open LJ Real Finset
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete
open Vib (Sites)
open Vib.Mod (Idx Valid)

def halfField {M : ℕ} (u v : Field M) := (1/2:ℝ) • u + (1/2:ℝ) • v

def clearField (a : Params) (k : ℕ) {M : ℕ} (u : Field M) :=
  ∀ i : Idx M k, ‖Vib.Mod.argument a i u‖ < 1

def wallCost (a : Params) {M k : ℕ} (i : Idx M k) (u : Field M) :=
  ψ ‖Vib.Mod.argument a i u‖

def blockEnergy (a : Params) (U : Correction) (l : ℝ) (R : ℕ) {M k : ℕ}
    (I : Finset (Idx M k)) (u : Field M) :=
  smoothEnergy a U l u + pinEnergy R u + ∑ i ∈ I, wallCost a i u

def curvature (c : ℝ) := min 1 (c/24)

variable {M R k : ℕ} {a : Params} {U : Correction} {l c C : ℝ}
  {u v : Field M}

lemma curvature_pos (hc : 0 < c) : 0 < curvature c := lt_min one_pos (by positivity)

lemma wall_decomposition (hb : 0 < a.b) (U : Correction) (k : ℕ) (l : ℝ) (u : Field M) :
    convexEnergy a U k l M u = ENNReal.ofReal (smoothEnergy a U l u) +
      ∑ i : Idx M k, wall ‖Vib.Mod.argument a i u‖ := by
  have idx {α : Type} (s : List α) (f : α → ℝ≥0∞) :
      (s.map f).sum = ∑ i : Fin s.length, f (s.get i) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum ((congrArg (List.map f) (List.ofFn_get s)).symm.trans List.map_ofFn)
  rw [convexEnergy]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range,Fintype.sum_sigma]
  simp only [Vib.Mod.argument,Vib.Mod.wallMap_norm hb,scaled,lengths,zero_add,
    List.map_map,Function.comp_def,idx]

lemma wall_good {x : ℝ} : wall x ≠ ⊤ ↔ x < 1 := by
  unfold wall
  split
  · exact iff_of_true ENNReal.zero_ne_top (by linarith)
  split <;> simp_all

lemma clear_iff (hb : 0 < a.b) :
    convexEnergy a U k l M u ≠ ⊤ ↔ clearField a k u := by
  rw [wall_decomposition hb,ENNReal.add_ne_top,ENNReal.sum_ne_top]
  simp only [wall_good,mem_univ,true_implies,clearField]
  exact ⟨And.right,fun h => ⟨ENNReal.ofReal_ne_top,h⟩⟩

lemma block_full (p : Valid a U l c C M) (h : clearField a k u) (R : ℕ) :
    blockEnergy a U l R (univ : Finset (Idx M k)) u =
      (convexEnergy a U k l M u).toReal + pinEnergy R u := by
  have w (i : Idx M k) (_ : i ∈ univ) := wall_good.mpr (h i)
  rw [wall_decomposition p.base,ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.mpr w),ENNReal.toReal_sum w,ENNReal.toReal_ofReal
      (p.forms.nonneg p.margin p.reg.choose_spec u)]
  exact add_right_comm _ _ _

lemma clearField.midpoint (hu : clearField a k u) (hv : clearField a k v) :
    clearField a k (halfField u v) ∧ ∀ i : Idx M k,
      wallCost a i (halfField u v) ≤ (wallCost a i u+wallCost a i v)/2 := by
  have law (i : Idx M k) := wall_mix (hu i) (hv i)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [clearField,wallCost,halfField,map_add,map_smul]
  exact ⟨fun i => (law i).1,fun i => (law i).2.trans_eq (by ring)⟩

lemma smooth_lower (p : Valid a U l c C M) (u : Field M) :
    c*Vib.Mod.edges u/2 ≤ smoothEnergy a U l u := by
  have low := Vib.Mod.support_lower ((Vib.smooth_energy p.margin p.reg.choose_spec M).of_le
    (m := 2) (by norm_num)) 0 u (B := c*Vib.Mod.edges u) fun y => (p.forms.bound y u).1
  simpa only [Vib.energy_origin p.margin,Vib.Mod.stationary_origin p.margin p.reg.choose_spec,
    zero_apply,zero_add] using low

lemma smooth_midpoint (p : Valid a U l c C M) (u v : Field M) :
    smoothEnergy a U l (halfField u v) ≤
      (smoothEnergy a U l u+smoothEnergy a U l v)/2 - c*Vib.Mod.edges (u-v)/8 := by
  let E := fun x : Field M => smoothEnergy a U l x
  let x := halfField u v
  let y := u-v
  have s : ContDiff ℝ 2 E := (Vib.smooth_energy p.margin p.reg.choose_spec M).of_le (by norm_num)
  have b (t : ℝ) (z : Field M) :
      t^2 * (c*Vib.Mod.edges y) ≤ Vib.Mod.D₂ E z (t • y) (t • y) := by
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc t t,← pow_two]
    exact mul_le_mul_of_nonneg_left (p.forms.bound z y).1 (sq_nonneg t)
  have m := Vib.Mod.support_lower s x ((1/2:ℝ) • y) (b _)
  have n := Vib.Mod.support_lower s x ((-1/2:ℝ) • y) (b _)
  rw [show x+(1/2:ℝ) • y = u by unfold x halfField y; module,map_smul,smul_eq_mul] at m
  rw [show x+(-1/2:ℝ) • y = v by unfold x halfField y; module,map_smul,smul_eq_mul] at n
  change E x ≤ (E u+E v)/2-c*Vib.Mod.edges y/8
  linarith only [m,n]

lemma pin_midpoint (R : ℕ) (u v : Field M) :
    pinEnergy R (halfField u v) = (pinEnergy R u+pinEnergy R v)/2 -
      ‖Vib.mean (pinSet R M) (u-v)‖^2/8 := by
  let P := Vib.mean (pinSet R M)
  change ‖P (halfField u v)‖^2/2 = (‖P u‖^2/2 + ‖P v‖^2/2)/2 - ‖P (u-v)‖^2/8
  rw [halfField,map_add,map_smul,map_smul,← smul_add,map_sub,norm_smul,mul_pow,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [parallelogram_law_with_norm ℝ (P u) (P v)]

theorem block_midpoint (p : Valid a U l c C M) (hu : clearField a k u) (hv : clearField a k v)
    (R : ℕ) (I : Finset (Idx M k)) :
    blockEnergy a U l R I (halfField u v) ≤
      (blockEnergy a U l R I u+blockEnergy a U l R I v)/2 -
      (c*Vib.Mod.edges (u-v)+‖Vib.mean (pinSet R M) (u-v)‖^2)/8 := by
  have b := sum_le_sum (s := I) fun i _ => (hu.midpoint hv).2 i
  rw [← sum_div,sum_add_distrib] at b
  unfold blockEnergy
  linarith only [smooth_midpoint p u v,pin_midpoint R u v,b]

end Orient.Swap.Str
