import Order.ConvexExtension
import Orient.Vib.Gra.Mass

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned

variable {b : Record} {p : Period} {y : b.Space} {l q c C : ℝ}
  {G : Net b p y l q} {phys : Bool} {F : b.Space → ℝ}

theorem Net.bounded (h : G.bounds phys c C F) (hc : 0 < c) (hC : 0 < C)
    (A : InputVec b →L[ℝ] b.Space) :
    ContDiff ℝ 2 (F ∘ A) ∧ ∃ M : ℝ, ∀ x v : InputVec b,
      Mod.D₂ (F ∘ A) x v v ∈ Set.Icc (c*G.gradient phys (A v)) (M*‖v‖^2) := by
  let B := 2 * (Fintype.card G.Sites : ℝ) * ‖A‖^2
  have grad (v : InputVec b) : G.gradient phys (A v) ≤ B * ‖v‖^2 := by
    have component (s : G.Sites) : ‖G.components phys (A v) s‖ ≤ ‖A‖ * ‖v‖ := by
      rw [Net.components, LinearIsometryEquiv.norm_map]
      refine le_trans ?_ (A.le_opNorm v)
      unfold Net.lift
      split
      · exact norm_le_pi_norm _ _
      rw [norm_zero]
      exact norm_nonneg _
    have total : 2 * G.gradient phys (A v) ≤ ∑ _ : G.Sites, (2 * (‖A‖ * ‖v‖))^2 := by
      rw [← G.stride_energy phys (A v) 0]
      refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (component _) (component _))
    rw [sum_const, card_univ, nsmul_eq_mul] at total
    unfold B
    linarith only [total]
  refine ⟨h.1.comp A.contDiff, c + C*B, fun x v => ?_⟩
  rw [Function.comp_def, Mod.hess_comp h.1 A]
  refine ⟨(h.2 (A x) (A v)).1, (h.2 (A x) (A v)).2.trans ?_⟩
  rw [add_mul, mul_assoc C]
  exact (mul_le_mul_of_nonneg_left (grad v) hC.le).trans
    (le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _)))

theorem massive_smooth {d : ℕ} {K : Vec d → ℝ} (hk : ContDiff ℝ 2 K) {M : ℝ}
    (bound : ∀ x v, Mod.D₂ K x v v ∈ Set.Icc 0 (M*‖v‖^2)) {t : ℝ} (ht : 0 < t) :
    SmoothEnergy (massive K t) := by
  have mass : ContDiff ℝ 2 (fun x : Vec d => t*‖x‖^2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  refine ⟨hk.add mass, 2*t, M+2*t, by positivity, fun x v => ?_⟩
  have eq : Mod.D₂ (massive K t) x v v = Mod.D₂ K x v v + 2*t*‖v‖^2 := by
    unfold massive
    rw [Mod.hess_add hk mass, (Mod.Line.along (mass.contDiffAt (x := x)) v).second.unique
      ((Mod.square_line x v).scale t).second]
    ring
  rw [eq, add_mul M]
  exact ⟨le_add_of_nonneg_left (bound x v).1, add_le_add (bound x v).2 le_rfl⟩

end Orient.Vib.Pinned
