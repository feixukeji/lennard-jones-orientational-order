import Orient.Rec.Mean

noncomputable section
open LJ Real MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Rec

lemma split_labels (b : Record) (F : (b.Label → Plane) → ℝ≥0∞) (m : Measurable F) :
    (∫⁻ z, F z) =
      ∫⁻ a : Fin b.fixed → Plane, ∫⁻ x : b.Space, F (Sum.elim a x) := by
  let E := (MeasurableEquiv.sumPiEquivProdPi (fun _ : b.Label => Plane)).symm
  have mp : MeasurePreserving E volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : b.Label => Plane)
  have join (a : Fin b.fixed → Plane) (x : b.Space) : E (a,x) = Sum.elim a x := by
    funext i
    cases i <;> rfl
  rw [← mp.lintegral_comp m, Measure.volume_eq_prod,
    lintegral_prod (fun z => F (E z)) (m.comp mp.measurable).aemeasurable]
  exact lintegral_congr fun a => lintegral_congr fun x => congrArg F (join a x)

lemma labels_volume {b : Record} {n : ℕ} (count : b.fixed+b.free = n)
    (F : (b.Label → Plane) → ℝ≥0∞) (m : Measurable F)
    (g : (Fin n → Plane) → ℝ≥0∞) (p : Period)
    (bound : ∀ x : Fin n → Plane, (∀ i, x i ∈ p.domain) → Function.Injective x →
      g x ≤ ∑ e : b.Label ≃ Fin n, F (x ∘ e)) :
    (n.factorial : ℝ≥0∞)⁻¹ *
      (∫⁻ x in univ.pi (fun _ : Fin n => p.domain), g x) ≤
        ∫⁻ z in univ.pi (fun _ : b.Label => p.domain), F z := by
  let D := univ.pi (fun _ : Fin n => p.domain)
  let W := univ.pi (fun _ : b.Label => p.domain)
  have same (e : b.Label ≃ Fin n) : (∫⁻ x in D, F (x ∘ e)) = ∫⁻ z in W, F z := by
    let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Plane) e
    have mp : MeasurePreserving E volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin n => Plane) e
    have pre : E ⁻¹' D = W :=
      Equiv.piCongrLeft_preimage_univ_pi (α := fun _ : Fin n => Plane) e (fun _ => p.domain)
    rw [← mp.setLIntegral_comp_preimage_emb E.measurableEmbedding (fun x => F (x ∘ e)) D, pre]
    refine lintegral_congr fun z => congrArg F (funext fun i => ?_)
    exact Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n => Plane) e z i
  have size : Fintype.card b.Label = n := by
    simpa only [Record.Label, Fintype.card_sum, Fintype.card_fin] using count
  have card : Fintype.card (b.Label ≃ Fin n) = n.factorial := by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq size), size]
  have meas (e : b.Label ≃ Fin n) : Measurable (fun x : Fin n → Plane => F (x ∘ e)) :=
    m.comp (Measurable.of_eval fun i => measurable_pi_apply (e i))
  rw [ENNReal.inv_mul_le_iff (by positivity) (by finiteness)]
  calc
    _ ≤ ∫⁻ x in D, ∑ e : b.Label ≃ Fin n, F (x ∘ e) := by
      have md : MeasurableSet D := MeasurableSet.univ_pi fun _ => p.domain_measurable
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem md, ae_restrict_of_ae (Local.ae_injective n)] with x hx inj
      exact bound x (fun i => hx i (mem_univ _)) inj
    _ = _ := by
      rw [lintegral_finsetSum _ (fun e _ => meas e), Finset.sum_congr rfl (fun e _ => same e),
        Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]

end Orient.Rec
