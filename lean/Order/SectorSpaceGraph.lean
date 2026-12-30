import Order.SectorSpaceDefs
import Orient.Evo.Period
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The ambient product includes every cloud value. Only derivative
coordinates are indexed by separated tuples with admissible colours. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical ENNReal
namespace Orient.Evo.SectorSpace

def domain (r : Run) (p : Period) (k : ℕ) : Set (Fin k → Plane) :=
  {x | ∀ i l, i ≠ l → r.a.η < sepDist p (x i) (x l)}

lemma domain_open (r : Run) (p : Period) (k : ℕ) : IsOpen (domain r p k) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
  by_cases eq : i = l
  · exact .of_forall fun _ ne => (ne eq).elim
  let δ := fun y : Fin k → Plane => ‖(x i-x l)-(y i-y l)‖
  have cont : Continuous δ :=
    (continuous_const.sub ((continuous_apply i).sub (continuous_apply l))).norm
  have small : δ x < sepDist p (x i) (x l) - r.a.η := by
    simpa [δ] using sub_pos.mpr (hx i l eq)
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds small)] with y hy _
  refine lt_of_lt_of_le (show r.a.η < sepDist p (x i) (x l) - δ y from
    lt_sub_comm.mp hy) (le_ciInf fun v => ?_)
  rw [sub_le_iff_le_add']
  refine (p.sep_le _ _ v).trans ?_
  simpa only [δ, add_sub_add_right_eq_sub] using
    norm_le_norm_sub_add (x i-x l+p.shift v) (y i-y l+p.shift v)

def coloured (r : Run) (j : ℕ) {k : ℕ} (σ : Fin k → Bits) :=
  ∀ i, ∀ b ∈ σ i, b ≤ r.a.topBit j

structure Index (r : Run) (j : ℕ) (p : Period) where
  k : ℕ
  σ : Fin k → Bits
  colors : coloured r j σ
  x : Fin k → Plane
  sep : x ∈ domain r p k
  n : ℕ
  order : n ≤ 7

abbrev Entry {r : Run} {j : ℕ} {p : Period} (i : Index r j p) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin i.n => Fin i.k → Plane) ℝ

abbrev Ambient (r : Run) (j : ℕ) (p : Period) :=
  ↥(lp (fun _ : Cloud => ℝ) ∞) × ↥(lp (fun i : Index r j p => Entry i) ∞)

variable {r : Run} {j : ℕ} {p : Period}

def Good (u : Ambient r j p) :=
  ∀ k (σ : Fin k → Bits) (hσ : coloured r j σ) (x : Fin k → Plane) (hx : x ∈ domain r p k),
    ContDiffAt ℝ 7 (readSector p σ u.1) x ∧
    ∀ n : ℕ, ∀ hn : n ≤ 7, u.2 ⟨k,σ,hσ,x,hx,n,hn⟩ = iteratedFDeriv ℝ n (readSector p σ u.1) x

private lemma good_zero : Good (0 : Ambient r j p) := by
  intro k σ hσ x hx
  change ContDiffAt ℝ 7 (0 : (Fin k → Plane) → ℝ) x ∧
    ∀ n : ℕ, n ≤ 7 → 0 = iteratedFDeriv ℝ n (0 : (Fin k → Plane) → ℝ) x
  exact ⟨contDiffAt_const, fun _ _ => by rw [iteratedFDeriv_zero]; rfl⟩

private lemma good_add {u v : Ambient r j p} (hu : Good u) (hv : Good v) : Good (u+v) := by
  intro k σ hσ x hx
  obtain ⟨a, da⟩ := hu k σ hσ x hx
  obtain ⟨b, db⟩ := hv k σ hσ x hx
  refine ⟨a.add b, fun n hn => ?_⟩
  have le : (n : WithTop ℕ∞) ≤ 7 := by exact_mod_cast hn
  exact (congrArg₂ (· + ·) (da n hn) (db n hn)).trans
    (iteratedFDeriv_add_apply (i := n) (a.of_le le) (b.of_le le)).symm

private lemma good_smul (c : ℝ) {u : Ambient r j p} (hu : Good u) : Good (c • u) := by
  intro k σ hσ x hx
  obtain ⟨a, da⟩ := hu k σ hσ x hx
  refine ⟨a.const_smul c, fun n hn => ?_⟩
  have le : (n : WithTop ℕ∞) ≤ 7 := by exact_mod_cast hn
  exact (congrArg (c • ·) (da n hn)).trans
    (iteratedFDeriv_const_smul_apply (a := c) (i := n) (a.of_le le)).symm

def graph (r : Run) (j : ℕ) (p : Period) : Submodule ℝ (Ambient r j p) where
  carrier := {u | Good u}
  zero_mem' := good_zero
  add_mem' := fun hu hv => good_add hu hv
  smul_mem' := fun c _ h => good_smul c h

def eval (r : Run) (j : ℕ) (p : Period) : graph r j p →ₗ[ℝ] (Cloud → ℝ) where
  toFun u := u.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eval_injective (r : Run) (j : ℕ) (p : Period) : Function.Injective (eval r j p) := by
  intro u v eq
  change (u.val.1 : Cloud → ℝ) = v.val.1 at eq
  refine Subtype.ext (Prod.ext (lp.ext eq) (lp.ext (funext fun i => ?_)))
  obtain ⟨k,σ,hσ,x,hx,n,hn⟩ := i
  have hu : Good u.val := u.property
  have hv : Good v.val := v.property
  exact ((hu k σ hσ x hx).2 n hn).trans
    ((congrArg (fun w => iteratedFDeriv ℝ n (readSector p σ w) x) eq).trans
      ((hv k σ hσ x hx).2 n hn).symm)

lemma eval_bound (u : graph r j p) : sectorBound r j p (eval r j p u) ‖u‖ := by
  have h : Good u.val := u.property
  constructor
  · intro X
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero u.val.1 X).trans (norm_fst_le u.val)
  intro k x σ hx hσ
  obtain ⟨smooth, read⟩ := h k σ hσ x hx
  refine ⟨smooth, fun n hn => ?_⟩
  exact (congrArg norm (read n hn)).symm.trans_le
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero u.val.2 ⟨k,σ,hσ,x,hx,n,hn⟩).trans
      (norm_snd_le u.val))

lemma realize (w : Cloud → ℝ) (M : ℝ) (h : sectorBound r j p w M) :
    ∃ u, eval r j p u = w ∧ ‖u‖ ≤ M := by
  let D (i : Index r j p) : Entry i := iteratedFDeriv ℝ i.n (readSector p i.σ w) i.x
  have hw (X) : ‖w X‖ ≤ M := h.1 X
  have hd (i : Index r j p) : ‖D i‖ ≤ M :=
    (h.2 i.k i.x i.σ i.sep i.colors).2 i.n i.order
  let u : Ambient r j p :=
    (⟨w, memℓp_infty ⟨M, forall_mem_range.mpr hw⟩⟩,
     ⟨D, memℓp_infty ⟨M, forall_mem_range.mpr hd⟩⟩)
  have good : Good u := fun k σ hσ x hx =>
    ⟨(h.2 k x σ hx hσ).1, fun _ _ => rfl⟩
  have nn := (abs_nonneg _).trans (h.1 ∅)
  refine ⟨⟨u, good⟩, rfl, ?_⟩
  exact norm_prod_le_iff.mpr ⟨lp.norm_le_of_forall_le (f := u.1) nn hw,
    lp.norm_le_of_forall_le (f := u.2) nn hd⟩

end Orient.Evo.SectorSpace
