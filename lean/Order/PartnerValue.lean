import Order.AcrossHoles

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {d l T : ℝ} {a : Params}

lemma Net.partner_value (G : Net b p y l a.analytic)
    (hd : 0 < d) (low : d ≤ l) (ht : 1 ≤ T) (hq : a.analytic ≤ 1/100)
    (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed + b.free)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (phys : Bool) (u : b.Space) :
    ∑ i, bill p b y T u i ≤ valueFactor d * T^3 * G.gradient phys u := by
  have hl := hd.trans_le low
  have tp := zero_lt_one.trans_le ht
  rw [bill_sum]
  refine (G.shallow_values hl hq buf ok card fixed phys u (by positivity : 0 ≤ 1024*T)).trans ?_
  have steps : 1+10*(1024*T)/l ≤ (1+10240/d)*T := by
    refine (add_le_add ht (div_le_div_of_nonneg_left (by positivity) hd low)).trans_eq ?_
    ring
  have radius : 16*(2*(1024*T))/l+5 ≤ (32768/d+5)*T := by
    refine (add_le_add (div_le_div_of_nonneg_left (by positivity) hd low)
      (show (5:ℝ) ≤ 5*T by linarith only [ht])).trans_eq ?_
    ring
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (G.gradient_nn phys u)
  have bound := mul_le_mul steps (pow_le_pow_left₀ (by positivity) radius 2)
    (sq_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold valueFactor
  ring

end Orient.Vib.Pinned
