import Orient.Vib.Confinement
import Orient.Vib.History

noncomputable section
open MeasureTheory Finset LJ LJ.Exp Orient.Concrete
open scoped ENNReal
namespace Orient.Vib

variable {M : ℕ}

lemma gauss_plane {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Plane => Real.exp (-t*‖x‖^2)) := by
  have a := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (t:ℂ)) (by simpa using ht) 0 (0:Plane)).norm
  simpa [Complex.norm_exp,← Complex.ofReal_pow] using a

lemma gauss_field {t : ℝ} (ht : 0 < t) (M : ℕ) :
    Integrable (fun u : Field M => Real.exp (-t*(∑ i, ‖u i‖^2))) := by
  have b := Integrable.fintype_prod (μ := fun _ : Sites M => volume)
    (f := fun _ x => Real.exp (-t*‖x‖^2)) (fun _ => gauss_plane ht)
  simp_rw [mul_sum,Real.exp_sum]
  exact b

lemma gauss (h : 0 < M) (c : ℝ) :
    Integrable (fun u : Field M => Real.exp (c - (∑ i, ‖u i‖^2)/(4*(M:ℝ)^2))) := by
  have ht : 0 < (4*(M:ℝ)^2)⁻¹ := by positivity
  convert (gauss_field ht M).const_mul (Real.exp c) using 1
  funext u
  rw [← Real.exp_add]
  congr 1; ring

lemma mean_dist {P : Finset (Sites M)} (hp : P.Nonempty) {u : Field M}
    {B : ℝ} (h : ∀ i j, ‖u i-u j‖ ≤ B) (i : Sites M) : ‖u i-mean P u‖ ≤ B := by
  have p : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  have a : ‖∑ j ∈ P, (u i-u j)‖ ≤ ∑ _ ∈ P, B :=
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => h i j)
  have e : u i-mean P u = (P.card:ℝ)⁻¹ • (∑ j ∈ P, (u i-u j)) := by
    rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,inv_smul_smul₀ p.ne']
    rfl
  rw [e,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ p]
  simpa only [sum_const,nsmul_eq_mul] using a

lemma pin_finite (K : Field M → ℝ≥0∞) {P : Finset (Sites M)} (hp : P.Nonempty) (c B : ℝ)
    (h : ∀ u, K u ≠ ⊤ → ∀ i j, ‖u i-u j‖ ≤ B) :
    (∫⁻ u, pinned K P c u) ≠ ⊤ := by
  have m : 0 < M := by obtain ⟨i,_⟩ := hp; exact (Nat.zero_le _).trans_lt i.1.isLt
  have p : (0:ℝ) < M := by exact_mod_cast m
  refine ne_top_of_le_ne_top (gauss m (c+B^2/2)).lintegral_lt_top.ne (lintegral_mono ?_)
  intro u
  unfold pinned
  split
  · exact bot_le
  rename_i hk
  have b (i) : ‖u i‖^2 ≤ 2*(B^2+‖mean P u‖^2) := by
    have a := (norm_sub_le_norm_sub_add_norm_sub (u i) (mean P u) 0).trans
      (add_le_add_left (mean_dist hp (h u hk) i) _)
    simp only [sub_zero] at a
    linarith [pow_le_pow_left₀ (norm_nonneg _) a 2,sq_nonneg (B-‖mean P u‖)]
  have z := sum_le_sum (s := univ) (fun i _ => b i)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at z
  have w : (∑ i, ‖u i‖^2)/(4*(M:ℝ)^2) ≤ B^2/2+‖mean P u‖^2/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (by linarith [ENNReal.toReal_nonneg (a := K u)]))

lemma R_pos {a : Params} (h : Numeric a) (j : ℕ) : 0 < a.R j := by
  have p := h.span j
  have z : (0:ℝ) < a.R j := by
    have : 0 < ((j:ℝ)+1)*(j+2) := by positivity
    linarith
  exact_mod_cast z

theorem ideal_finite {a : Params} (v : a.Valid) (c : a.Cold) (ha : Numeric a)
    (U : Correction) (j : ℕ) : (D.run a U).ideal j ≠ ⊤ := by
  let r := D.run a U
  let M := a.M j
  let C := (M:ℝ)^2*(a.β*(a.μ-eT a.w.m a.w.n (r.tRef j))+
    r.site (r.zeroBit j) (r.spacing j)-Real.log a.β)
  have hp : (pinSet (a.R j) M).Nonempty := pin_nonempty (R_pos ha j)
  exact pin_finite (r.complete j (r.spacing j) M) hp C
    (4*M*(M*(2*(a.b*Real.sqrt a.β)))) (fun u hk => diameter (a := a)
      (U := r.zeroBit j) (n := a.topBit j) (l := r.spacing j) v.2.2.2.2.2.2.2.1 c.1 hk)

end Orient.Vib
