import Orient.Vib.Mod.Budget

/-! Assembly of the concrete `Family`: the two remaining parameter
estimates concern spacing and changes in the correction. -/
noncomputable section
open Filter Orient.Concrete Orient.Vib.FinVol
namespace Orient.Vib.Mod

def SmallLists (r : Run) (δ : ℝ) :=
  ∀ U, ReferenceInput r U → ∀ M ≥ 4, ∀ x ∈ FinVol.interval r.a.w, ListBound r.a U x δ M

def Parameters (r : Run) (B : ℝ) :=
  (∀ U, ReferenceInput r U → ∀ k, ∀ᶠ M in atTop, ∀ᶠ n in atTop,
    FinVol.Spacing (model r.a M U k n) (FinVol.interval r.a.w) (sites M) B) ∧
  (∀ U, ReferenceInput r U → ∀ V, ReferenceInput r V → ∀ δ ≥ 0, PlaneNorm r.a.η (U-V) δ →
    ∀ k x, x ∈ FinVol.interval r.a.w → ∀ᶠ M in atTop, ∀ᶠ n in atTop,
    Change (model r.a M U k n x) (model r.a M V k n x) (sites M) B δ)

theorem families (tr : MidpointTransport) (bl : BrascampLieb) :
    ∃ A > 0, ∀ w, ∃ δ > 0, ∀ᶠ a in table w, ∀ U,
      SmallLists (D.run a U) δ → ∀ B ≥ A, Parameters (D.run a U) B →
      Nonempty (Family (D.run a U) B) := by
  obtain ⟨A,hA,H⟩ := activation tr bl
  refine ⟨A,hA,fun w => ?_⟩
  obtain ⟨δ,c,C,hd,hc,_,q⟩ := uniform_forms w
  refine ⟨δ,hd,?_⟩
  filter_upwards [q,activation_rate w hc] with a g r
  intro U f B hB e
  have valid (V) (hv : ReferenceInput (D.run a U) V) (M) (hm : 4 ≤ M)
      (x) (hx : x ∈ FinVol.interval a.w) : Valid a V x c C M := by
    obtain ⟨L,_,reg,_⟩ := hv.1
    exact g V L reg x hx M hm (f V hv M hm x hx)
  refine ⟨⟨dim,model a,hA.le.trans hB,?_,e.2,?_⟩⟩
  · intro V hv k
    filter_upwards [e.1 V hv k,eventually_ge_atTop 4] with M h hm
    exact ⟨fun x hx => (valid V hv M hm x hx).limit (by omega) U k,h⟩
  intro V hv k l h x hx
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (8*2^l)] with M hm hM
  refine .of_forall fun n => ?_
  have p := valid V hv M hm x hx
  have j : 0 < M := by omega
  have z := H p h hM (by unfold startMass; positivity : 0 < startMass M) r.1 r.2 n _ _
    (p.model_eq j k n).1 (p.model_eq j l n).1
  exact widen (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
    (show 0 ≤ sites M by unfold sites; positivity)) (sq_nonneg _)) z

end Orient.Vib.Mod
