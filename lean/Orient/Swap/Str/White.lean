import Orient.Swap.Str.Metric
import Orient.Swap.Str.Coupling

/-! Isometric coordinates on the graph of the weighted difference map.
This includes the zero-dimensional case. -/
noncomputable section
open Set LJ Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {V : Finset Lattice} {h : ℝ}

def restrict (V : Finset Lattice) : Patch →ₗ[ℝ] (V → Plane) where
  toFun z i := z i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extendByZero (V : Finset Lattice) : (V → Plane) →ₗ[ℝ] Patch where
  toFun z i := if e : i ∈ V then z ⟨i,e⟩ else 0
  map_add' x y := by ext1 i; by_cases e : i ∈ V <;> simp [e]
  map_smul' t x := by ext1 i; by_cases e : i ∈ V <;> simp [e]

lemma restrict_extend (V : Finset Lattice) (z : V → Plane) :
    restrict V (extendByZero V z) = z := by
  funext i
  simp [restrict,extendByZero,i.property]

private abbrev Graph (V : Finset Lattice) := PiLp 2 (fun _ : V ⊕ edges V => Plane)

private def head (e : edges V) : V := ⟨tip e.val,(Finset.mem_filter.mp e.property).2⟩
private def tail (e : edges V) : V :=
  ⟨e.val.1,(Finset.mem_product.mp (Finset.mem_filter.mp e.property).1).1⟩

private def embed (p : Profile V h) : (V → Plane) →ₗ[ℝ] Graph V where
  toFun z := WithLp.toLp 2 (Sum.elim z fun e =>
    h • (p.χ (head e) • z (head e) - p.χ (tail e) • z (tail e)))
  map_add' x y := by
    ext1 i
    cases i with
    | inl => rfl
    | inr e =>
      simp only [PiLp.add_apply,Sum.elim_inr,Pi.add_apply,smul_add,smul_sub]
      abel
  map_smul' t z := by
    ext1 i
    cases i with
    | inl => rfl
    | inr e =>
      simp only [RingHom.id_apply,PiLp.smul_apply,Sum.elim_inr,Pi.smul_apply,
        smul_sub]
      module

private lemma injective (p : Profile V h) : Function.Injective (embed p) := by
  intro x y e
  funext i
  exact congrArg (fun z : Graph V => z (.inl i)) e

private lemma graph_norm (p : Profile V h) (x : Patch) :
    ‖embed p (restrict V x)‖^2 = metric p x := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  change (∑ i : V, ‖x i‖^2) +
    (∑ e : edges V, ‖h • (scale p.χ x (tip e.val) - scale p.χ x e.val.1)‖^2) = _
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← Finset.mul_sum]
  rw [metric,gradient,mass₂,← V.sum_attach,← (edges V).sum_attach]
  rfl

structure White (p : Profile V h) where
  dim : ℕ
  coords : (V → Plane) ≃ₗ[ℝ] Vec dim
  norm : ∀ x : Patch, ‖coords (restrict V x)‖^2 = metric p x

theorem whiten (p : Profile V h) : Nonempty (White p) := by
  let e := LinearEquiv.ofInjective (embed p) (injective p)
  let b := stdOrthonormalBasis ℝ (LinearMap.range (embed p))
  refine ⟨_,e.trans b.repr.toLinearEquiv,fun x => ?_⟩
  change ‖b.repr (e (restrict V x))‖^2 = _
  rw [LinearIsometryEquiv.norm_map]
  exact graph_norm p x

lemma strict_norm {d : ℕ} (A : Vec d →L[ℝ] Vec d)
    (h : ∀ x, x ≠ 0 → ‖A x‖^2 < ‖x‖^2) : ‖A‖ < 1 := by
  by_cases ne : (Metric.sphere (0:Vec d) 1).Nonempty
  · obtain ⟨x,hx,m⟩ := (isCompact_sphere (0:Vec d) 1).exists_isMaxOn ne
      A.continuous.norm.continuousOn
    have e : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have b := h x (by intro a; simp [a] at e)
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg (A x))
      fun y hy => m (mem_sphere_zero_iff_norm.mpr hy)) ?_
    nlinarith [norm_nonneg (A x)]
  exact lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm le_rfl
    fun x hx => (ne ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩).elim) zero_lt_one

namespace White
variable {p : Profile V h} (w : White p)

def project : Patch →ₗ[ℝ] Vec w.dim := w.coords.toLinearMap.comp (restrict V)

def multiplier : Vec w.dim →L[ℝ] Vec w.dim :=
  let d : (V → Plane) →ₗ[ℝ] (V → Plane) :=
    { toFun := fun z i => p.σ i • z i
      map_add' := by intro x y; ext1 i; exact smul_add _ _ _
      map_smul' := by intro t z; ext1 i; exact smul_comm (p.σ i) t (z i) }
  (w.coords.toLinearMap.comp (d.comp w.coords.symm.toLinearMap)).toContinuousLinearMap

lemma commute (x : Patch) : w.multiplier (w.project x) = w.project (scale p.σ x) := by
  change w.coords (fun i => p.σ i • w.coords.symm (w.coords (restrict V x)) i) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma cost (x y : Patch) : ‖w.project x-w.project y‖^2 = metric p (x-y) := by
  rw [← map_sub]
  exact w.norm _

lemma measurable : Measurable w.project := by
  have r : Measurable (restrict V) := Measurable.of_eval fun i => measurable_pi_apply i.val
  exact w.coords.toLinearMap.continuous_of_finiteDimensional.measurable.comp r

lemma strict (hh : 0 < h) : ‖w.multiplier‖ < 1 := by
  apply strict_norm
  intro x hx
  let z := extendByZero V (w.coords.symm x)
  have e : w.project z = x := by
    change w.coords (restrict V (extendByZero V (w.coords.symm x))) = x
    rw [restrict_extend,LinearEquiv.apply_symm_apply]
  have nz : ∃ i ∈ V, z i ≠ 0 := by
    by_contra! off
    have r : restrict V z = 0 := funext fun i => off i i.property
    apply hx
    rw [← e]
    change w.coords (restrict V z) = 0
    rw [r,map_zero]
  rw [← e,w.commute]
  exact (w.norm _).trans_lt ((contract hh p z nz).trans_eq (w.norm z).symm)

def blend (a : Lattice → ℝ) (x y : Patch) :=
  (2:ℝ)⁻¹ • (x + y + scale a (x-y))

lemma outputs (x y : Patch) :
    mix w.multiplier (w.project x,w.project y) = w.project (blend p.σ x y) ∧
    mix (-w.multiplier) (w.project x,w.project y) = w.project (blend p.σ y x) := by
  simp only [mix,blend,map_smul,map_add,← map_sub,w.commute,neg_apply,true_and]
  have e : scale p.σ (y-x) = -scale p.σ (x-y) := by
    rw [← neg_sub x y]
    ext1 i
    simp only [scale,Pi.neg_apply,smul_neg]
  rw [e,map_neg,add_comm (w.project y)]

end White
end Orient.Swap.Str
