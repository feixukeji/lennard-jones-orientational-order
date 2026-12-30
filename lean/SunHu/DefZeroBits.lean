import SunHu.DefChannel

/-! §5.3. Removing all active one bits from the correction, with the
actual triangular array of activation times. The estimates are applied
to increments at every intermediate assignment, independently of whether
that assignment has positive probability. -/
open Real Filter Finset
open scoped Classical
noncomputable section
namespace SunHu.Defect

variable {ι α : Type*}
def reset (σ : ι → Bool) (i : ι) (k : ι) := if i = k then false else σ k

theorem bit_path {f : (ι → Bool) → ℝ} {h : ι → ℝ} (e : ∀ σ i, |f σ-f (reset σ i)| ≤ h i) (σ : ι → Bool) (S : Finset ι)
    (hit : ∀ i, σ i = true → i ∈ S) :
    |f σ-f (fun _ => false)| ≤ ∑ i ∈ S, h i := by
  induction S using Finset.induction_on generalizing σ with
  | empty =>
    have z : σ = fun _ => false := by
      funext i
      have t := hit i
      simp at t
      exact t
    simp [z]
  | @insert i S hS ih =>
    have t : ∀ j, reset σ i j = true → j ∈ S := by
      intro j p
      unfold reset at p
      split at p
      next => contradiction
      next ne => exact (mem_insert.mp (hit _ p)).resolve_left (Ne.symm ne)
    rw [sum_insert hS]
    exact (abs_sub_le _ (f (reset σ i)) _).trans (add_le_add (e _ i) (ih _ t))

/-- For a single changed bit compare both configurations with the
configuration in which its atom is deleted. -/
theorem single_change {d β : ℝ} (small : exp (-(d*β)) ≤ 1/2)
    (U : ℕ → (ι → Bool) → ℝ) (i : ι) (k j : ℕ)
    (init : ∀ σ, U k σ = U k (reset σ i))
    (early : j < k → ∀ σ, U j σ = U j (reset σ i))
    (remove : ∀ l, k ≤ l → l < j → ∀ σ, ∃ v : ℝ,
      |U (l+1) σ-U l σ-v| ≤ Scale.decay d β l ∧
      |U (l+1) (reset σ i)-U l (reset σ i)-v| ≤ Scale.decay d β l)
    (σ) : |U j σ-U j (reset σ i)| ≤ 4*Scale.decay d β k := by
  rcases lt_or_ge j k with a|a
  · rw [early a,sub_self,abs_zero]
    unfold Scale.decay
    positivity
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
  let G := fun l => U (k+l) σ - U (k+l) (reset σ i)
  have e (l : ℕ) (hl : l ∈ range m) :
      |G (l+1)-G l| ≤ 2*Scale.decay d β (k+l) := by
    obtain ⟨v,h,t⟩ := remove (k+l) (by omega) (by have := mem_range.mp hl; omega) σ
    dsimp only [G]
    rw [←Nat.add_assoc]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h,abs_le.mp t])
  have b := (abs_sum_le_sum_abs (fun l => G (l+1)-G l) (range m)).trans (sum_le_sum e)
  have z : G 0 = 0 := sub_eq_zero.mpr (init _)
  rw [sum_range_sub,z,sub_zero,←mul_sum] at b
  apply b.trans
  linarith [Scale.shifted_sum small k m]

variable {B d : ℝ}
def Temperature (B d β : ℝ) :=
  1 ≤ β ∧ exp (-(d*β)) ≤ 1/2 ∧ ∀ i : ℕ, Scale.R β B i^2 * Scale.decay d β i ≤ 1

theorem temperature (h : 1 ≤ B) (p : 0 < d) :
    ∀ᶠ β : ℝ in atTop, Temperature B d β := by
  filter_upwards [eventually_ge_atTop 1,Scale.half p,Scale.absorb_poly h one_pos p 2]
    with β b e t
  refine ⟨b,e,?_⟩
  intro i
  rw [Scale.decay,neg_mul,exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  apply le_trans _ (t i)
  rw [one_mul]
  exact pow_le_pow_left₀ ((sq_nonneg β).trans (Scale.lower h _ i))
    (by unfold Scale.size;linarith) 2

variable {β : ℝ} [Fintype ι]

theorem remove_bits (temp : Temperature B d β)
    (U : ℕ → (ι → Bool) → ℝ) (j : ℕ) (σ : ι → Bool) (m : Marks α)
    (cell : ι → ℕ × α) (introAt : ℕ × α → ℕ) {P : ℝ} (p : 0 < P)
    (active : ∀ i, σ i = true → cell i ∈ m.selected)
    (installed : ∀ a ∈ m.selected, Marks.side a.1 ≤ Scale.R β B (introAt a))
    (packing : ∀ a ∈ m.selected,
      ((univ.filter (fun i => cell i = a ∧ σ i = true)).card : ℝ) ≤ P*Marks.side a.1^2)
    (init : ∀ i a, a ≤ introAt (cell i) → ∀ τ, U a τ = U a (reset τ i))
    (remove : ∀ i l, introAt (cell i) ≤ l → l < j → ∀ τ, ∃ v : ℝ,
      |U (l+1) τ-U l τ-v| ≤ Scale.decay d β l ∧
      |U (l+1) (reset τ i)-U l (reset τ i)-v| ≤ Scale.decay d β l) :
    |U j σ-U j (fun _ => false)| ≤ 4*P*m.W := by
  let S := univ.filter (fun i => σ i = true)
  let c (i) := 4*Scale.decay d β (introAt (cell i))
  have e (τ) (i) : |U j τ - U j (reset τ i)| ≤ c i :=
    single_change temp.2.1 U i _ _ (init _ _ le_rfl) (fun k => init _ _ k.le) (remove i) τ
  apply (bit_path (h:=c) e σ S (fun i h => mem_filter.mpr ⟨mem_univ i,h⟩)).trans
  rw [←sum_fiberwise_of_maps_to (g:=cell) (t:=m.selected)
    (fun i h => active i (mem_filter.mp h).2) c]
  have k (a) (ha : a ∈ m.selected) : (∑ i ∈ S with cell i = a, c i) ≤ 4*P := by
    have count : ((S.filter (fun i => cell i = a)).card:ℝ) ≤ P*Marks.side a.1^2 := by
      simpa only [S,filter_filter,and_comm] using packing _ ha
    have b : P*Marks.side a.1^2 ≤ P*(Scale.R β B (introAt a))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (zero_le_one.trans (Marks.side_ge _)) (installed _ ha) 2) p.le
    rw [sum_congr rfl (g:=fun _ => 4*Scale.decay d β (introAt a))
      (fun i h => by unfold c;rw [(mem_filter.mp h).2]),sum_const,nsmul_eq_mul]
    have r := mul_le_mul_of_nonneg_right (count.trans b)
      (show 0 ≤ Scale.decay d β (introAt a) from (exp_pos _).le)
    linarith [mul_le_mul_of_nonneg_left (temp.2.2 (introAt a)) p.le]
  apply (sum_le_sum k).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]
  have sm : (m.selected.card:ℝ) ≤ m.W := by linarith [m.cardinal.1,Nat.cast_nonneg (α:=ℝ) m.failures.card]
  exact mul_le_mul_of_nonneg_left sm (by positivity)

end SunHu.Defect
