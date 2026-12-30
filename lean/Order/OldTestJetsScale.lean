import Order.StarJets
import Orient.Swap.Loc.Near
import Orient.Swap.Str.Levels
import Orient.Evo.Low.Trigger

noncomputable section
open LJ Filter Set Real
open scoped Classical
namespace Orient.Swap.Jet.OldTest
open Concrete

def upper (a : Params) (j : ℕ) := (a.tol j+a.tol (j+1))/2

structure Scale (a : Params) (j : ℕ) (l : ℝ) : Prop extends BandSize a j l where
  num : Numeric a
  valid : a.Valid
  rs : RefillScale a
  long : 1000*K₀ a ≤ a.Lstar
  ksmall : 40*K₀ a ≤ a.R j
  length : (a.R j:ℝ)⁻¹ ≤ l
  ub : l ≤ K₀ a
  cz : a.cz ∈ Icc (a.R j:ℝ)⁻¹ 1
  edge : a.c₁*a.τ ∈ Icc (a.R j:ℝ)⁻¹ 1
  amp : a.C₁*a.lam ∈ Icc (a.R j:ℝ)⁻¹ 1
  b : a.b ∈ Icc (a.R j:ℝ)⁻¹ 1
  tau : a.τ ∈ Ioc (0:ℝ) (1/1000)
  low : ((a.R j:ℝ)^4)⁻¹ ≤ a.tol j
  gap : ((a.R j:ℝ)^4)⁻¹ ≤ OldTest.upper a j-a.tol j
  top : OldTest.upper a j ≤ 1/500
  levels : last a j ≤ a.R j
  mesh_pos : ∀ k ∈ Finset.Icc 1 (last a j), 0 < mesh a (a.R j) k

variable {a : Params} {j : ℕ} {l : ℝ}

lemma Scale.hr (s : Scale a j l) : 1000 ≤ (a.R j:ℝ) := by exact_mod_cast s.big
lemma Scale.one (s : Scale a j l) : 1 ≤ (a.R j:ℝ) := by linarith only [s.hr]
lemma Scale.large (s : Scale a j l) : 512 ≤ (a.R j:ℝ) := by linarith only [s.hr]
lemma Scale.room (s : Scale a j l) {p : Period} (hp : a.radius j ≤ p.L) :
    40*K₀ a*a.R j < p.L/8 := by
  have k := K_large a
  have hr := s.hr
  have pos : 0 < K₀ a * a.R j := by positivity
  change a.Lstar * (a.R j:ℝ) ≤ p.L at hp
  linarith only [pos,hp,mul_le_mul_of_nonneg_right s.long (Nat.cast_nonneg (α := ℝ) (a.R j))]

private lemma tolerance_gap (num : Numeric a) (big : 1000 ≤ (a.R j:ℝ))
    (h : (a.R j:ℝ)⁻¹ ≤ a.τ) :
    ((a.R j:ℝ)^4)⁻¹ ≤ upper a j-a.tol j := by
  let R := (a.R j:ℝ)
  have rp : 0 < R := by unfold R; linarith
  have idx : (j:ℝ)+1 ≤ R := by
    have step : j < a.B^j := (Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_left (by have := num.base; omega : 2 ≤ a.B) j)
    have β : 1 ≤ a.β := by linarith [num.big,num.cold]
    have ini : 0 < ⌈a.β^2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    unfold R
    exact_mod_cast (show j+1 ≤ a.R j from (Nat.succ_le_of_lt step).trans (Nat.le_mul_of_pos_left _ ini))
  have eq : upper a j-a.tol j = a.τ/(16*((j:ℝ)+1)*((j:ℝ)+1+1)) := by
    unfold upper Params.tol
    push_cast
    field_simp
    ring
  rw [eq]
  have le : 16*((j:ℝ)+1)*((j:ℝ)+1+1) ≤ R^3 := by
    calc
      _ ≤ 16*R*(2*R) := by gcongr; unfold R at *; linarith
      _ = 32*R^2 := by ring
      _ ≤ _ := by rw [pow_succ' R 2]; gcongr; unfold R; linarith
  exact le_trans (le_of_eq (by field_simp : (R^4)⁻¹ = R⁻¹ / R^3))
    (div_le_div₀ ((inv_pos.mpr rp).le.trans h) h (by positivity) le)

private lemma knobs (w : Window) :
    ∀ᶠ a in table w, 1000*K₀ a ≤ a.Lstar ∧ 40*K₀ a ≤ a.β ∧
      a.cz⁻¹ ≤ a.β ∧ (a.c₁*a.τ)⁻¹ ≤ a.β ∧ (a.C₁*a.lam)⁻¹ ≤ a.β ∧
      a.b⁻¹ ≤ a.β ∧ a.τ⁻¹ ≤ a.β ∧ a.b ≤ 1 ∧ a.c₁ ∈ Ioc (0:ℝ) 1 := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  let k := 30*(1+Gen.spacing w.m w.n)
  filter_upwards [knobs_large (by decide : 11 < 26) (1000*k),
    knobs_large (by decide : 8 < 26) 1,knobs_large (by decide : 9 < 26) 1] with f h u b
  filter_upwards [eventually_ge_atTop (40*k),eventually_ge_atTop ((f 4)⁻¹)⁻¹,
    eventually_ge_atTop ((f 8)⁻¹*(f 7)⁻¹)⁻¹,eventually_ge_atTop (f 13*(f 18)⁻¹)⁻¹,
    eventually_ge_atTop ((f 9)⁻¹)⁻¹,eventually_ge_atTop ((f 7)⁻¹)⁻¹] with β a c e g d t
  exact fun _ _ => ⟨h.le,a,c,e,g,d,t,inv_le_one_of_one_le₀ b.le,
    inv_pos.mpr (zero_lt_one.trans u),inv_le_one_of_one_le₀ u.le⟩

lemma scales (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j, (run a U).Spaced j →
      Scale a j ((run a U).spacing j) := by
  filter_upwards [knobs w,test_scale w,band_size w,refill_scale w,
    Str.strip_uniform w,Str.all_levels w 1 (fun _ => 1),
    show ∀ᶠ a in table w, a.τ ≤ 1/1000 from by
      apply table_iff.mpr
      refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
      filter_upwards [knobs_large (by decide : 7 < 26) 1000] with f h
      exact .of_forall fun _ _ _ => show (f 7)⁻¹ ≤ 1/1000 by rw [one_div]; gcongr]
    with a k ts band rs strips levels tiny
  intro num valid U j sp
  obtain ⟨long,small,cz,edge,amp,b,tau,b1,c1⟩ := k
  have h := band num valid U j sp
  have big : 1000 ≤ (a.R j:ℝ) := by exact_mod_cast h.big
  have rb := radius_ge num j
  have inv {x : ℝ} (p : 0 < x) (e : x⁻¹ ≤ a.β) : (a.R j:ℝ)⁻¹ ≤ x :=
    (inv_anti₀ (inv_pos.mpr p) (e.trans rb)).trans_eq (inv_inv x)
  have tl := inv ts.τ.1 tau
  have hl : 1 ≤ a.C*(run a U).spacing j := num.pos _ (sp.1 _ le_rfl).1
  refine ⟨h,num,valid,rs,long,small.trans rb,inv h.pos ?_,(spacing_range valid sp le_rfl).2,
    ⟨inv ts.cz.1 cz,ts.cz.2⟩,⟨inv (mul_pos c1.1 ts.τ.1) edge,
    (mul_le_of_le_one_left ts.τ.1.le c1.2).trans ts.τ.2⟩,⟨inv ts.small.1 amp,ts.small.2⟩,
    ⟨inv valid.2.2.2.2.2.2.2.1 b,b1⟩,⟨ts.τ.1,tiny⟩,?_,tolerance_gap num big tl,?_,?_,?_⟩
  · have : ((run a U).spacing j)⁻¹ ≤ a.C := (inv_le_iff_one_le_mul₀ h.pos).mpr hl
    linarith only [this,num.big,num.cold]
  · refine le_trans ?_ (Evo.Low.tolerance a ts.τ.1 j).1
    refine le_trans ?_ (div_le_div_of_nonneg_right tl (by norm_num : (0:ℝ) ≤ 4))
    rw [div_eq_mul_inv,← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [show 4 = 1+3 from rfl,pow_add,pow_one]
    exact mul_le_mul_of_nonneg_left ((show (4:ℝ) ≤ a.R j by linarith).trans
      (le_self_pow₀ (by linarith) (by decide))) (by positivity)
  · unfold upper
    linarith only [tiny,(Evo.Low.tolerance a ts.τ.1 j).2.2,
      (Evo.Low.tolerance a ts.τ.1 (j+1)).2.2]
  · have e := levels num j (last a j) le_rfl
    rw [one_mul,pow_one] at e
    omega
  intro k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := Finset.mem_Icc.mp hk; omega : k ≠ 0)
  exact (strips num j n (Finset.mem_Icc.mp hk).2 true).1

end Orient.Swap.Jet.OldTest
