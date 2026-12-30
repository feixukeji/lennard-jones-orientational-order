import Order.TermLine
import Order.ShieldAcceleration
import Order.ShieldSupport

/-! A spacing variation changes both the argument of the rank average
and the scale of each cutoff. Outside the support we use a zero germ,
so the line of shifted positions never needs to cross a collision. -/
noncomputable section
open LJ hiding phi
open Finset Real Filter Topology
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

theorem shield_joint_bound {B η τ : ℝ} (hb : 0 ≤ B) (he : 0 < η) (ht : 0 < τ) :
    ∃ A > 0, ∀ {a : Params} {x L δ : ℝ} {U : Correction}, Margin a x → 1 ≤ a.β →
      a.η = η → a.pairTol = τ → listRadius a = B →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ (k : ℕ) (h : ℝ) (q v : Patch) (D : ℝ), q 0 = 0 → v 0 = 0 → 0 < D →
        (∀ i ∈ insert 0 (offsets (B*2^k)), ‖v i‖ ≤ D) →
        ∃ d e, Line (fun t : ℝ => shielded a U (x+t*h) k (q+t • v)) d e ∧
          |e| ≤ A*δ*(3/32:ℝ)^k*(((2:ℝ)^k)^2*h^2+D^2) := by
  obtain ⟨K,hk,sh⟩ := moving_charge hb he ht
  obtain ⟨C,hc,ph⟩ := phi_line he hb
  have kp := zero_lt_one.trans_le hk
  have cp := zero_lt_one.trans_le hc
  refine ⟨4*K*C*(2*(1+B)^2),by positivity,?_⟩
  intro a x L δ U m hβ eta tol rad reg norm hd k h q v D hq hv dp bd
  subst η τ B
  let B := listRadius a
  let s := (√a.β)⁻¹
  let z := triPoint x+s • q
  let w := h • triPoint 1+s • v
  let Z := (1+B)*2^k*|h|+D
  have b : 0 ≤ B := hb
  have zp : 0 < Z := by unfold Z; positivity
  have hh : |h| ≤ Z := le_trans (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right b)
      (one_le_pow₀ (by norm_num)))) (le_add_of_nonneg_right dp.le)
  rcases shield_support m b k q v hq h with off|⟨sep,near⟩
  · refine ⟨0,0,(Line.const 0).congr ?_,by rw [abs_zero]; positivity⟩
    exact off.mono fun t ht => mul_eq_zero_of_left ht _
  obtain ⟨a₁,a₂⟩ := moving_bound m hβ k q v h D B b dp.le near bd
  obtain ⟨d,e,cut,val,first,second⟩ := sh m rfl rfl k q v h _ zp hh a₁
  obtain ⟨l,r,jet,p,f,g⟩ := ph reg norm hd k z w Z (by simp [z,triPoint_zero,hq])
    (by simp [w,triPoint_zero,hv]) sep zp.le a₂
  refine ⟨_,_,(cut.mul jet).congr (.of_forall fun t => ?_),?_⟩
  · simp only [shielded,shift_line,z,w,s]
  simp only [zero_mul,zero_smul,add_zero]
  have sq : Z^2 ≤ 2*(1+B)^2*(((2:ℝ)^k)^2*h^2+D^2) := by
    let X := (1+B)*2^k*|h|
    have t : (X+D)^2 ≤ 2*X^2+2*D^2 := by linarith [sq_nonneg (X-D)]
    rw [show X^2 = (1+B)^2*((2:ℝ)^k)^2*h^2 by unfold X; rw [mul_pow,sq_abs,mul_pow]] at t
    change (X+D)^2 ≤ _
    linarith only [t,le_mul_of_one_le_left (sq_nonneg D)
      (one_le_pow₀ (le_add_of_nonneg_right b) (n := 2))]
  refine (product_estimate hk hc hd (by positivity) zp.le
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/16:ℝ) ≤ 3/32) k)
    val first second p f g).trans ?_
  exact (mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ 4*K*C*δ*(3/32:ℝ)^k)).trans_eq
    (by unfold B; ring)

end Orient.Vib.Mod
