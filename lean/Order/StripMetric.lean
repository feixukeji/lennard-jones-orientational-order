import Order.WeightedEdges
import Orient.Swap.Str.Coordinates

/-! Isometric strip coordinates for the minimum of the endpoint weights.
The edge set counts the two orientations of each edge. -/
noncomputable section
open LJ Orient.Concrete Filter
open scoped Classical
namespace Orient.Swap.Str

variable {V : Finset Lattice} {h : ℝ}

private abbrev GraphSpace (V : Finset Lattice) := PiLp 2 (fun _ : V ⊕ edges V => Plane)

private def graphMap (p : Profile V h) : (V → Plane) →ₗ[ℝ] GraphSpace V where
  toFun z := WithLp.toLp 2 (Sum.elim z fun e =>
    h • edgeWeight p e.val • (extendByZero V z (tip e.val) - extendByZero V z e.val.1))
  map_add' x y := by
    ext1 i
    cases i with
    | inl => rfl
    | inr e =>
      simp only [PiLp.add_apply,Sum.elim_inr,map_add,Pi.add_apply,smul_add,smul_sub]
      abel
  map_smul' t z := by
    ext1 i
    cases i with
    | inl => rfl
    | inr e =>
      simp only [RingHom.id_apply,PiLp.smul_apply,Sum.elim_inr,map_smul,Pi.smul_apply,smul_sub]
      module

private lemma graph_sq (p : Profile V h) (x : Patch) :
    ‖graphMap p (restrict V x)‖^2 = stripForm p x := by
  have a (i : Lattice) (hi : i ∈ V) : extendByZero V (restrict V x) i = x i := by
    simp [extendByZero,restrict,hi]
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  unfold stripForm mass₂
  rw [← V.sum_attach,← (edges V).sum_attach,Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
  intro e _
  obtain ⟨b,c⟩ := Finset.mem_filter.mp e.property
  change ‖h • edgeWeight p e.val • (extendByZero V (restrict V x) (tip e.val) -
    extendByZero V (restrict V x) e.val.1)‖^2 = _
  rw [a (tip e.val) c,a _ (Finset.mem_product.mp b).1]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

/-- The strip norm, multiplier, and both exchanged fields in one basis. -/
def StripCoordinates (V : Finset Lattice) (h : ℝ) (p : Profile V h) :=
  ∃ (d : ℕ) (E : (V → Plane) ≃ₗ[ℝ] Vec d) (M : Vec d →L[ℝ] Vec d), ‖M‖ < 1 ∧
    let project := E.toLinearMap.comp (restrict V)
    ∀ x y : Patch, ‖project x - project y‖^2 = stripForm p (x-y) ∧
      mix M (project x,project y) = project (White.blend p.σ x y) ∧
      mix (-M) (project x,project y) = project (White.blend p.σ y x)

set_option maxHeartbeats 1500000 in
theorem strip_metric_coordinates (hh : 0 < h) (p : Profile V h) : StripCoordinates V h p := by
  have inj : Function.Injective (graphMap p) := by
    intro x y e
    exact funext fun i => congrArg (fun z : GraphSpace V => z (.inl i)) e
  let e := LinearEquiv.ofInjective (graphMap p) inj
  let b := stdOrthonormalBasis ℝ (LinearMap.range (graphMap p))
  let E := e.trans b.repr.toLinearEquiv
  let F := E.toLinearMap.comp (restrict V)
  let D : (V → Plane) →ₗ[ℝ] (V → Plane) :=
    { toFun := fun z i => p.σ i • z i
      map_add' := by intro x y; ext1 i; exact smul_add _ _ _
      map_smul' := by intro t z; ext1 i; exact smul_comm (p.σ i) t (z i) }
  let M := (E.toLinearMap.comp (D.comp E.symm.toLinearMap)).toContinuousLinearMap
  have sq (x : Patch) : ‖F x‖^2 = stripForm p x := by
    change ‖b.repr (e (restrict V x))‖^2 = _
    rw [LinearIsometryEquiv.norm_map]
    exact graph_sq p x
  have commute (x : Patch) : M (F x) = F (scale p.σ x) := by
    change E (D (E.symm (E (restrict V x)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨_,E,M,strict_norm M ?_,?_⟩
  · intro x hx
    let z := extendByZero V (E.symm x)
    have ez : F z = x := by
      change E (restrict V (extendByZero V (E.symm x))) = x
      rw [restrict_extend,LinearEquiv.apply_symm_apply]
    have nz : ∃ i ∈ V, z i ≠ 0 := by
      by_contra! off
      have a : restrict V z = 0 := funext fun i => off i i.property
      apply hx
      rw [← ez]
      change E (restrict V z) = 0
      rw [a,map_zero]
    rw [← ez,commute,sq,sq]
    exact strip_contract hh p z nz
  intro project x y
  refine ⟨by rw [← map_sub]; exact sq _,?_⟩
  change mix M (F x,F y) = F _ ∧ mix (-M) (F x,F y) = F _
  simp only [mix,White.blend,map_smul,map_add,← map_sub,commute,neg_apply,true_and]
  have a : scale p.σ (y-x) = -scale p.σ (x-y) := by
    rw [← neg_sub x y]
    ext1 i
    simp only [scale,Pi.neg_apply,smul_neg]
  rw [a,map_neg,add_comm (F y)]

/-- A simultaneous choice for all scales and both kinds of strip. -/
theorem strip_table (w : Window) : ∀ᶠ a in table w, Numeric a →
    ∀ j n, n+1 ≤ last a j → ∀ both,
      ∃ p : Profile (strips (a.R j) (n+1) both) (mesh a (a.R j) (n+1)),
        p.σ = sigma ∘ coord (a.R j) (n+1) both ∧
        p.χ = chi ∘ coord (a.R j) (n+1) both ∧ StripCoordinates _ _ p := by
  filter_upwards [ready w] with a ha
  intro num j n hn both
  obtain ⟨u⟩ := ha num j n hn both
  exact ⟨u.prof,u.correct,u.weight,strip_metric_coordinates (Nat.cast_pos.mpr u.mesh_pos) u.prof⟩

end Orient.Swap.Str
