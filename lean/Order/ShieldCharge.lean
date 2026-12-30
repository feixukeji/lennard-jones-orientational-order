import Order.ShieldLine
import Order.ShieldGrowth

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete

theorem shield_rate_at {B η τ : ℝ} (hb : 0 ≤ B) (he : 0 < η) (ht : 0 < τ)
    {ρ : ℝ} (hrate : 4/63 ≤ ρ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a : Params} {l : ℝ}, Margin a l → a.η = η → a.pairTol = τ →
      ∀ (k : ℕ) (z q v : Patch) (D : ℝ), let V := offsets (B*2^k)
      (∀ i ∈ insert 0 V, ∀ j ∈ insert 0 V, i ≠ j → l ≤ ‖z i-z j‖) →
      0 < D → (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      ∃ d e, Line (fun t : ℝ => shield a V z (q+t • v)) d e ∧
        |shield a V z q| ≤ 1 ∧
        |d| * (1/16:ℝ)^k ≤ K*ρ^k*((√a.β)⁻¹*D) ∧
        |e| * (1/16:ℝ)^k ≤ K*ρ^k*((√a.β)⁻¹*D)^2 := by
  obtain ⟨C, m, hc, line⟩ := shield_line
  obtain ⟨A, ha, first⟩ := log_absorb m hb
  obtain ⟨E, hE, second⟩ := log_absorb (m * 2) hb
  let L := C * (2 / (τ * η))
  let C₁ := 2 * exp 1 * L
  let C₂ := 8 * exp 1 * L^2
  let K := C₁ * A + C₂ * E + 1
  have cp := zero_lt_one.trans_le hc
  have lp : 0 < L := by unfold L; positivity
  have p₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have p₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have n₁ := mul_nonneg p₁ (zero_le_one.trans ha)
  have n₂ := mul_nonneg p₂ (zero_le_one.trans hE)
  refine ⟨K, le_add_of_nonneg_left (add_nonneg n₁ n₂), ?_⟩
  intro a l mar eta tol k z q v D V sep hd bound
  obtain ⟨d, e, hline, hd₁, he₂⟩ := line mar V z q v D sep hd bound
  refine ⟨d, e, hline, ?_, ?_⟩
  · obtain ⟨S, _, _, factors⟩ := shield_factors V
    rw [factors]
    refine (abs_of_nonneg (prod_nonneg fun _ _ => (step_unit _).1)).trans_le ?_
    exact prod_le_one₀ (fun _ _ => (step_unit _).1) (fun _ _ => (step_unit _).2)
  let X := (√a.β)⁻¹ * D
  let N := 1 + log (shieldSize V)
  have hl : η ≤ l := by linarith only [eta, mar.gap, mar.eta]
  have pl := he.trans_le hl
  have pb := sqrt_pos.mpr mar.beta
  have px : 0 ≤ X := by unfold X; positivity
  have pn : 0 ≤ N := add_nonneg zero_le_one (log_nonneg (shieldSize_one V))
  have scale : 2*D / (a.pairTol * √a.β * l) ≤ 2 / (τ * η) * X := by
    rw [tol]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ τ * √a.β))).trans_eq ?_
    simp only [X, div_eq_mul_inv, mul_inv]
    ring
  have size : C * N^m * (2*D / (a.pairTol * √a.β * l)) ≤ L * N^m * X := by
    refine (mul_le_mul_of_nonneg_left scale (by positivity : 0 ≤ C * N^m)).trans_eq ?_
    unfold L
    ring
  have absorb {y r b s x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : y ≤ r * b * x)
      (growth : b * (1/16 : ℝ)^k ≤ s * (4/63 : ℝ)^k) (cost : r * s ≤ K) :
      y * (1/16 : ℝ)^k ≤ K * ρ^k * x := by
    refine (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ (1/16 : ℝ)^k)).trans ?_
    rw [mul_right_comm, mul_assoc r b]
    apply mul_le_mul_of_nonneg_right _ hx
    refine (mul_le_mul_of_nonneg_left growth hr).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul cost (pow_le_pow_left₀ (by norm_num) hrate _) (by positivity)
      (by unfold K; positivity)
  constructor
  · refine absorb (b := N^m) p₁ px ?_ (first k) (by unfold K; linarith only [n₂])
    refine hd₁.trans ((mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 2 * exp 1)).trans_eq ?_)
    unfold C₁
    ring
  refine absorb (b := N^(m * 2)) p₂ (sq_nonneg X) ?_ (second k) (by unfold K; linarith only [n₁])
  have nonneg : 0 ≤ C * N^m * (2*D / (a.pairTol * √a.β * l)) := by rw [tol]; positivity
  refine he₂.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg size 2)
    (by positivity : 0 ≤ 8 * exp 1)).trans_eq ?_)
  rw [pow_mul]
  unfold C₂
  ring

theorem shield_rate {B η τ : ℝ} (hb : 0 ≤ B) (he : 0 < η) (ht : 0 < τ)
    {ρ : ℝ} (hrate : 4/63 ≤ ρ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a : Params} {l : ℝ}, Margin a l → a.η = η → a.pairTol = τ →
      ∀ (k : ℕ) (q v : Patch) (D : ℝ), let V := offsets (B*2^k)
      0 < D → (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      ∃ d e, Line (fun t : ℝ => shield a V (triPoint l) (q+t • v)) d e ∧
        |shield a V (triPoint l) q| ≤ 1 ∧
        |d| * (1/16:ℝ)^k ≤ K*ρ^k*((√a.β)⁻¹*D) ∧
        |e| * (1/16:ℝ)^k ≤ K*ρ^k*((√a.β)⁻¹*D)^2 := by
  obtain ⟨K,hk,h⟩ := shield_rate_at hb he ht hrate
  refine ⟨K,hk,fun {a l} m eta tol k q v D => h m eta tol k (triPoint l) q v D ?_⟩
  intro i _ j _ ne
  rw [triPoint_sub]
  exact tri_le (sub_ne_zero.mpr ne) _

end Orient.Vib.Mod
