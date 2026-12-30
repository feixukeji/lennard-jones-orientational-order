import Order.HolePrices
import Order.PartnerCount
import Order.PartnerValue
import Order.PartnerVariation
import Order.PartnerJump

noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Pinned
open Concrete

theorem extras_bound (w : Window) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ a in table w, ∀ l ∈ FinVol.interval a.w,
      ∀ {b : Record} {p : Period} {y : b.Space} (G : Net b p y l a.analytic),
      Buffered a p b y l → (b.placed p y).card = b.fixed + b.free →
      separated p a.η (b.placed p y) → b.K = univ.image (fun j => p.wrap (b.pin j)) →
      ∀ T ≥ R, ∀ n : ℕ, ∀ S : ℕ → Shell b, (∀ k < n, (S k).valid p y (T*2^k)) →
      ContDiff ℝ 2 (extras a p y n S) ∧ ∀ u v,
        |Mod.D₂ (extras a p y n S) u v v| ≤ ε*G.gradient true v := by
  obtain ⟨A,ha,D⟩ := shell_variation w
  let d := baseLength w
  have hd : 0 < d := base_pos w
  have hc : 0 < holeCost A d := by unfold holeCost countFactor valueFactor; positivity
  obtain ⟨R,hr,tail⟩ := cost_tail hc he
  refine ⟨R,hr,?_⟩
  filter_upwards [D,analytic_range w,buffer_range w,FinVol.domains w] with a est q range' dom
  intro l mem b p y G buf card sep fixed T large n S val
  have low : d ≤ l := (range' l mem).1
  have ht (k : ℕ) : 1 ≤ T*2^k := one_le_mul_of_one_le_of_one_le
    (hr.trans large) (one_le_pow₀ (by norm_num))
  have sm (k) (hk : k ∈ range n) := (est (ht k) (val k (mem_range.mp hk))).1
  refine ⟨ContDiff.sum sm,fun u v => ?_⟩
  unfold extras
  rw [Mod.hess_sum _ (fun k => (S k).energy a p y) sm]
  refine tail T large n _ (G.gradient_nn true v) _ (fun k hk => ?_)
  have cost := (est (ht k) (val k hk)).2 u v
  have fee := G.partner_value hd low (ht k) q.1 q.2 buf card fixed true v
  have rows := partner_count hd low (ht k) (dom.margin _ mem).eta (range' l mem).2 q.1
    card sep buf
  have jumpBound := Shell.jump_sum (val k hk) v rows
  have t := zero_lt_one.trans_le (ht k)
  have cf : 0 < countFactor d := by unfold countFactor; positivity
  exact cost.trans ((mul_le_mul_of_nonneg_left (jumpBound.trans
    (mul_le_mul_of_nonneg_left fee (by positivity))) (by positivity)).trans_eq
      (shell_cost ha hd t))

end Orient.Vib.Pinned
