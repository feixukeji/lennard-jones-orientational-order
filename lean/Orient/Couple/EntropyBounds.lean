import Orient.Couple.Entropy

open MeasureTheory Filter Set
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {R : Measure (Vec d)} {r j k : Vec d → ℝ} {H K : ℝ}
  {f g : Vec d → Vec d}

theorem entropy_pair (hp : Input R r j H) (hq : Input R r k K)
    (hf : Output R r f) (hg : Output R r g)
    (hd : ∀ᵐ x ∂R, j x * k x ≤ jac f x * jac g x) :
    ∃ H' K', HasEntropy (R.map f) H' ∧ HasEntropy (R.map g) K' ∧ H+K ≤ H'+K' := by
  obtain ⟨p,hpi,rfl,hp⟩ := hp
  obtain ⟨q,hqi,rfl,hq⟩ := hq
  obtain ⟨a,b,ha,hb,hf,ef⟩ := hf
  obtain ⟨u,v,hu,hv,hg,eg⟩ := hg
  have he : ∀ᵐ x ∂R, a x + u x ≤ p x + q x := by
    filter_upwards [hp,hq,hf,hg,hd] with x h₁ h₂ h₃ h₄ h₅
    have hlog := Real.log_le_log (mul_pos h₁.1 h₂.1) h₅
    rw [Real.log_mul h₁.1.ne' h₂.1.ne', Real.log_mul h₃.2.1.ne' h₄.2.1.ne'] at hlog
    linarith only [hlog,h₁.2,h₂.2,h₃.2.2,h₄.2.2]
  have hi : Integrable a R := by
    apply integrable_between ha hb ((hpi.add hqi).sub hv)
    filter_upwards [hf,hg,he] with x h₁ h₂ h₃
    exact ⟨h₁.1,show a x ≤ p x + q x - v x by linarith [h₂.1]⟩
  have hi' : Integrable u R := by
    apply integrable_between hu hv ((hpi.add hqi).sub hb)
    filter_upwards [hf,hg,he] with x h₁ h₂ h₃
    exact ⟨h₂.1,show u x ≤ p x + q x - b x by linarith [h₁.1]⟩
  refine ⟨_,_,ef hi,eg hi',?_⟩
  have hint := integral_mono_ae (hi.add hi') (hpi.add hqi) he
  rw [integral_add' hi hi',integral_add' hpi hqi] at hint
  linarith

theorem entropy_segment (hp : Input R r j H) (hq : Input R r k K)
    (hf : Output R r f) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hd : ∀ᵐ x ∂R, 0 < j x → 0 < k x →
      (1-t)*Real.log (j x) + t*Real.log (k x) ≤ Real.log (jac f x)) :
    ∃ h, HasEntropy (R.map f) h ∧ (1-t)*H+t*K ≤ h := by
  obtain ⟨p,hpi,rfl,hp⟩ := hp
  obtain ⟨q,hqi,rfl,hq⟩ := hq
  obtain ⟨a,b,ha,hb,hf,ef⟩ := hf
  have he : ∀ᵐ x ∂R, a x ≤ (1-t)*p x + t*q x := by
    filter_upwards [hp,hq,hf,hd] with x h₁ h₂ h₃ h₄
    linarith only [h₃.2.2,h₄ h₁.1 h₂.1, mul_le_mul_of_nonneg_left h₁.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left h₂.2 ht.1]
  have hs := (hpi.const_mul (1-t)).add (hqi.const_mul t)
  have hi := integrable_between ha hb hs
    ((hf.and he).mono fun _ h => ⟨h.1.1,h.2⟩)
  refine ⟨_,ef hi,?_⟩
  have hint := integral_mono_ae hi hs he
  rw [integral_add' (hpi.const_mul _) (hqi.const_mul _), integral_const_mul,
    integral_const_mul] at hint
  linarith

end Orient.Couple
