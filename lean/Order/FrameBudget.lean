import Order.FrameTest
import Order.LongScale

/-! Sum the marginal budgets over the actual chart coordinates. -/
noncomputable section
open LJ Real Finset MeasureTheory Filter
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {a : Params} {U : Correction} {D : Finset Lattice} {M N top : ℕ}
    {x c C t r : ℝ}

def Frame.remainderForce (p : Frame D M) (a : Params) (U : Correction)
    (x : ℝ) (top n : ℕ) (r : ℝ) (z : Vec (Mod.dim M)) (i : Index D) :=
  Mod.farForce a U x top n r (p.site i) (unitPlane (slot D i).2) z

def Frame.multipliers (p : Frame D M) (a : Params) (top n : ℕ)
    (z : Vec (Mod.dim M)) (i : Index D) :=
  Mod.multiplierAt a n top 4 (p.site i) z

theorem far_sum (w : Window) (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      0 ≤ a.normBudget → ∀ x ∈ interval a.w, ∀ {M C t}, Mod.Valid a U x c C M → 0 < t →
      ∀ top n, 8*2^top ≤ M → ∀ r, 1 ≤ r → ∀ D (p : Frame D M),
      ∃ g, Budget (Mod.measure (regularBase a U top x n (M := M)) t)
        g ((D.card*2:ℕ)*(K/(r^5*√r))) ∧
        ∀ z, normSq (p.remainderForce a U x top n r z) ≤ g z := by
  obtain ⟨K,hK,h⟩ := Mod.far_budget w hc
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with a b
  intro U L reg norm hd x hx M C t q ht top n big r hr D p
  choose g pay cost using fun i : Index D => b U L reg norm hd x hx q ht top n big r hr
    (p.site i) _ (unitPlane_norm (slot D i).2)
  have e := Budget.sum (s := univ) fun j _ => pay j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  exact ⟨_,e,fun z => sum_le_sum fun i _ => cost i z⟩

theorem mult_sum :
    ∃ K > 0, ∀ {D M top a U x c C t},
      Mod.Valid a U x c C M → 0 < t → 8*2^top ≤ M → 1 ≤ c*a.b^2/9216*a.β →
      ∀ (p : Frame D M) n, Budget (Mod.measure (regularBase a U top x n (M := M)) t)
        (fun z => ∑ j, (p.multipliers a top n z j)^26) ((D.card*2:ℕ)*K) := by
  obtain ⟨K,hK,h⟩ := Mod.multiplier_budget midpointTransport brascampLieb 4
    (by decide : 26 ≠ 0)
  refine ⟨K,hK,?_⟩
  intro D M top a U x c C t val ht big rate p n
  have e := Budget.sum (s := univ) fun j _ => h val big ht rate n (p.site j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  exact e

theorem far_norm {A : ℝ} (u v : Index D → ℝ) :
    normSq (fun j => A*(u j-v j)) ≤ 2*A^2*normSq u + 2*A^2*normSq v := by
  rw [normSq,normSq,normSq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_pow]
  nlinarith only [mul_nonneg (sq_nonneg A) (sq_nonneg (u i+v i))]

theorem far_scaled {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    {j : ℕ} {A K L m : ℝ} (hm : 0 < N) (size : D.card ≤ N^2)
    (ha : 0 < A) (hk : 0 < K) (hl : 1 ≤ L) (hr : 1 ≤ r) (gap : (N:ℝ) ≤ L*2^j*r)
    (pay : Budget P f ((D.card*2:ℕ)*(K/(r^5*√r)))) :
    Budget P (fun z => (2*A^2/weight N m)*f z)
      ((4*A^2*K*L^6)*64^j*decay N (Cpl.factor N m)) := by
  have hp := weight_pos (Nat.cast_pos.mpr hm : 0 < (N:ℝ)) m
  have rp := zero_lt_one.trans_le hr
  refine (pay.mul (by positivity)).mono ?_
  have ds : ((D.card*2:ℕ):ℝ) ≤ (N:ℝ)^2*2 := by exact_mod_cast Nat.mul_le_mul_right 2 size
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ds
    (by positivity : 0 ≤ K/(r^5*√r))) (by positivity : 0 ≤ 2*A^2/weight N m)).trans ?_
  have lim := mul_le_mul_of_nonneg_left (long_scale (m := m) hm hr hl gap)
    (by positivity : 0 ≤ 4*A^2*K)
  convert lim using 1 <;> ring

end Orient.Vib.Block
