import Order.PathSmall
import Order.ProfileEnds
import Orient.Swap.Loc.DiscData

noncomputable section
open LJ LJ.Local Filter Real
open scoped Classical
namespace Orient.Swap.Str.ExchangeMotion
open Concrete

def limit (a : Params) (l : ℝ) := √a.β * min (a.η/4) (l*a.τ/1000)

structure Bounds (a : Params) (j k : ℕ) (l : ℝ) : Prop where
  big : 4 ≤ a.R j
  wide : 8 ≤ width (a.R j) k
  cp : 0 < a.c₁*a.τ
  old : √a.β * (2*(a.c₁*a.τ)) ≤ limit a l / 4
  ideal : 2*(810*(a.b*√a.β)) ≤ limit a l / 4
  slow : ∀ (both : Bool) (v : Lattice) (i : Fin 6),
    |part (coord (a.R j) k both (v+eu i)) - part (coord (a.R j) k both v)| *
      (2*size a j) ≤ limit a l / 4

private lemma tuning (w : Window) : ∀ᶠ a in table w,
    32*a.c₁ ≤ a.η ∧ 1000*a.b ≤ a.c₁*a.τ := by
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  change 0 < η at hη
  intro _ _ _ _ _ _
  have order := after (by decide : 9 < 26) (fun f => 1000*f 8*f 7) (by
    intro f i hi x
    simp [Function.update_of_ne (by omega : 8 ≠ i),Function.update_of_ne (by omega : 7 ≠ i)])
  filter_upwards [order,knobs_large (by decide : 7 < 26) 0,
    knobs_large (by decide : 8 < 26) (32/η)] with f next ht hc
  have pc : 0 < f 8 := lt_trans (by positivity) hc
  have pb : 0 < f 9 := lt_trans (by positivity) next
  refine .of_forall fun _ _ _ => ?_
  change 32*(f 8)⁻¹ ≤ η ∧ 1000*(f 9)⁻¹ ≤ (f 8)⁻¹*(f 7)⁻¹
  constructor
  · rw [← div_eq_mul_inv,div_le_iff₀ pc]
    linarith only [(div_lt_iff₀ hη).mp hc]
  field_simp
  linarith only [next]

-- The strip scale already controls the profile error in units of b.
private lemma profile_cost {a : Params} {j k : ℕ} {B : ℝ} (hb : 1 ≤ B)
    (num : Numeric a) (bp : 0 < a.b) (sc : stripScale a B) (hk : k ≤ last a j)
    (hw : 0 < width (a.R j) k) :
    B/(width (a.R j) k:ℝ) * (2*size a j) ≤ a.b*√a.β := by
  let r := root8 (a.R j)
  obtain ⟨big,budget,power⟩ := sc.2 j
  have one : 1 ≤ r := by unfold r; linarith only [big]
  have wide : r^2 ≤ (width (a.R j) k:ℝ) := by
    have u : 4*shoulder (a.R j) k ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (by decide : 192 ≠ 0) zero_le_one
      rw [one_pow]
      exact (le_mul_of_one_le_right (by unfold shoulder root8; positivity)
        (one_le_pow₀ (n := 144) one)).trans (power k hk hw)
    unfold shoulder at u
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at u
    exact (pow_le_pow_right₀ one (by decide : 2 ≤ 7)).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans u)
  have pos := zero_lt_one.trans_le hb
  have cp := zero_lt_one.trans_le num.big
  have coeff : 2*B*a.C ≤ a.b*r := by
    linarith only [budget,mul_pos pos cp]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change B*(2*(a.C*√a.β*r)) ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left wide (by positivity : 0 ≤ a.b*√a.β))
  linarith only [mul_le_mul_of_nonneg_right coeff (show 0 ≤ √a.β*r by positivity)]

theorem scales (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j, (run a U).Spaced j →
      ∀ k, k ≤ last a j → Bounds a j k ((run a U).spacing j) := by
  obtain ⟨B,hb,lip⟩ := profile_lipschitz
  filter_upwards [tuning w,fill_size w,strip_scale w B,all_levels w 2 (fun _ => 160)]
    with a tune fill scale levels
  intro num valid U j sp k hk
  have f := fill num valid U j sp
  have wide : 8 ≤ width (a.R j) k := by
    rw [width,Nat.le_div_iff_mul_le (by positivity)]
    exact le_trans (le_of_eq (by ring)) (levels num j k hk)
  have hw : 0 < width (a.R j) k := by omega
  have bp : 0 < a.b := valid.2.2.2.2.2.2.2.1
  let l := (run a U).spacing j
  have cp := pos_of_mul_pos_left f.cp f.τ.τ.1.le
  have cap : 2*(a.c₁*a.τ) ≤ min (a.η/4) (l*a.τ/1000) / 4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact le_min (by linarith only [tune.1,mul_le_of_le_one_right cp.le f.τ.τ.2])
      (by linarith only [f.tight])
  have old : √a.β * (2*(a.c₁*a.τ)) ≤ limit a l / 4 := by
    rw [limit,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left cap (sqrt_nonneg _)
  have ideal : 2*(810*(a.b*√a.β)) ≤ limit a l / 4 := by
    linarith only [old,mul_le_mul_of_nonneg_right tune.2 (sqrt_nonneg a.β),
      mul_nonneg bp.le (sqrt_nonneg a.β)]
  refine ⟨by have := f.big; omega,wide,f.cp,old,ideal,?_⟩
  intro both v i
  let g := coord (a.R j) k both
  have step : |g (v+eu i)-g v| ≤ 1/(width (a.R j) k:ℝ) :=
    coord_adjacent (both := both) (e := (v,i)) hw
  have diff : |sigma (g (v+eu i))-sigma (g v)| ≤ B/(width (a.R j) k:ℝ) := by
    refine (lip _ (coord_unit hw _) _ (coord_unit hw _)).2.1.trans ?_
    exact (mul_le_mul_of_nonneg_left step (zero_le_one.trans hb)).trans_eq
      (by rw [← mul_div_assoc,mul_one])
  have pd : |part (g (v+eu i))-part (g v)| ≤ B/(width (a.R j) k:ℝ) := by
    unfold part
    rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans diff
  have cost := profile_cost hb num bp (scale num) hk hw
  have cp' := zero_lt_one.trans_le num.big
  refine (mul_le_mul_of_nonneg_right pd (by unfold size; positivity)).trans (cost.trans ?_)
  linarith only [ideal,mul_nonneg bp.le (sqrt_nonneg a.β)]

end Orient.Swap.Str.ExchangeMotion
