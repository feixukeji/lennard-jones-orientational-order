import Order.FrameWindow

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma nearby_total (hl : 0 < l) (pin : b.K.Nonempty) :
    ∑ s, G.nearby s/(G.width s:ℝ)^2 ≤ 48000 * ∑ s, G.costAt s := by
  let windows (n : ℕ) : Finset (Σ _ : G.Sites, Lattice) :=
    univ.sigma fun s => ball (n*G.width s)
  let shift (e : Σ _ : G.Sites, Lattice) : Σ _ : G.Sites, Lattice :=
    ⟨move G.frame e.2 e.1, e.2⟩
  have inj : Function.Injective shift := by
    rintro ⟨s, v⟩ ⟨j, w⟩ eq
    have hv : v = w := congrArg (fun e : Σ _ : G.Sites, Lattice => e.2) eq
    subst w
    have same : move G.frame v s = move G.frame v j := congrArg Sigma.fst eq
    rw [(move G.frame v).injective same]
  have one (s : G.Sites) : 1 ≤ (G.width s : ℝ) := by exact_mod_cast G.width_pos s
  have pos (s : G.Sites) : 0 < (G.width s : ℝ) := zero_lt_one.trans_le (one s)
  let charge (j : G.Sites) := 9 * G.costAt j / (G.width j : ℝ)^2
  have nn (j) : 0 ≤ charge j :=
    div_nonneg (mul_nonneg (by norm_num) (G.cost_nn j)) (sq_nonneg _)
  have compare (e) (he : e ∈ windows 12) :
      shift e ∈ windows 36 ∧
      G.costAt (shift e).1 / (G.width e.1 : ℝ)^2 ≤ charge (shift e).1 := by
    have mem : e.2 ∈ ball (12*G.width e.1) := (mem_sigma.mp he).2
    obtain ⟨upper, lower⟩ := G.width_compare hl pin e.1 mem
    constructor
    · refine mem_sigma.mpr ⟨mem_univ _, Rec.Fibre.in_ball.mpr ?_⟩
      change hex e.2 ≤ 36*G.width (move G.frame e.2 e.1)
      have := Rec.Fibre.in_ball.mp mem
      omega
    · have le : (G.width (shift e).1 : ℝ) ≤ 3*G.width e.1 := by exact_mod_cast upper
      unfold charge
      rw [div_le_iff₀ (pow_pos (pos e.1) 2), div_mul_eq_mul_div,
        le_div_iff₀ (pow_pos (pos (shift e).1) 2)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos _).le le 2)
        (G.cost_nn (shift e).1)).trans_eq (by ring)
  calc
    _ = ∑ e ∈ windows 12, G.costAt (shift e).1 / (G.width e.1 : ℝ)^2 := by
      unfold windows
      rw [sum_sigma]
      simp only [nearby, sum_div, shift]
    _ ≤ ∑ e ∈ windows 36, charge e.1 :=
      sum_le_sum_of_injOn shift inj.injOn (image_subset_iff.mpr fun e he => (compare e he).1)
        (fun e he => (compare e he).2) (fun e _ _ => nn e.1)
    _ ≤ 48000 * ∑ s, G.costAt s := by
      unfold windows
      rw [sum_sigma, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have size := ball_card (36*G.width j)
      push_cast at size
      have count : ((ball (36*G.width j)).card : ℝ) ≤ (73*(G.width j : ℝ))^2 :=
        size.trans (pow_le_pow_left₀ (by positivity) (by linarith only [one j]) 2)
      change (∑ _ ∈ ball (36*G.width j), charge j) ≤ 48000 * G.costAt j
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right count (nn j)).trans ?_
      unfold charge
      rw [← mul_div_assoc, div_le_iff₀ (pow_pos (pos j) 2)]
      linarith only [mul_nonneg (G.cost_nn j) (sq_nonneg (G.width j : ℝ))]

end Orient.Vib.Pinned.Net
