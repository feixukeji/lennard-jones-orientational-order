import Orient.Rec.Recolour
import Orient.Rec.Clean
import Orient.Design.Timing

/-! Replacing Uⱼ by the all-zero correction. It suffices to charge all
selected roots at every stage, since even Rᵢ₊₁² times the increment is
summable uniformly in j. -/
noncomputable section
open LJ LJ.Exp Set Filter Real
open scoped Classical
namespace Orient.Rec
open Concrete.Code

def scaleCost (w : Window) (η : ℝ) := (4*Gen.spacing w.m w.n/η + 5)^2
def cheap (a : Params) := ∀ i, 2*scaleCost a.w a.η * (a.R (i+1):ℝ)^2 * a.drift i ≤
  (1/2:ℝ)^(i+1)

lemma cheap_eventually (w : Window) : ∀ᶠ a in table w, cheap a := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  filter_upwards [knobs_large (by decide : 22 < 26) 0] with h hd
  let B := (⌈h 14⌉₊:ℝ)
  let d := (h 22)⁻¹
  let K := scaleCost w η
  have dp : 0 < d := inv_pos.mpr hd
  have b : 0 ≤ B := Nat.cast_nonneg _
  have k : 0 ≤ K := sq_nonneg _
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Concrete.poly_exp (8*K*B^2) d (1/2) 4 dp (by norm_num),
    Concrete.poly_exp (B^2) d (1/2) 0 dp (by norm_num)] with β hb e f
  intro t _ i
  simp only [pow_zero,mul_one] at f
  have l : (⌈β^2⌉₊:ℝ) ≤ 2*β^2 := by nlinarith [Nat.ceil_lt_add_one (sq_nonneg β)]
  change 2*K*((⌈β^2⌉₊*⌈h 14⌉₊^(i+1):ℕ):ℝ)^2 * exp (-d*β*(i+1)) ≤ _
  rw [Nat.cast_mul,Nat.cast_pow]
  change 2*K*((⌈β^2⌉₊:ℝ)*B^(i+1))^2 * exp (-d*β*(i+1)) ≤ _
  calc
    _ ≤ 2*K*((2*β^2)*B^(i+1))^2 * exp (-d*β*(i+1)) := by gcongr
    _ = (8*K*B^2*β^4*exp (-d*β)) * (B^2*exp (-d*β))^i := by
      rw [mul_pow (B^2),← exp_nat_mul,show -d*β*(i+1) = -d*β + i*(-d*β) by ring,
        exp_add,pow_succ B,← pow_mul B, mul_comm 2 i, pow_mul]
      ring
    _ ≤ _ := by
      rw [pow_succ' _ i]
      exact mul_le_mul e (pow_le_pow_left₀ (by positivity) f _) (by positivity) (by norm_num)

variable {r : Run} {i j : ℕ} {p : Period} {X : Cloud}

lemma affected_le (hx : r.admissible j p X) (v : r.a.Valid) (sp : r.Spaced j)
    (hr : LargeR r.a) (hij : i ≤ j) :
    ((affected (r.a.topBit i) X).card:ℝ) ≤
      (selections r j p X).card * (scaleCost r.a.w r.a.η * (r.a.R i:ℝ)^2) := by
  let R := (r.a.R i:ℝ)
  have hb := v.2.2.2.2.2.2.2.2.2.2.2.2.1
  have g : (1:ℝ) ≤ R := by
    unfold R
    exact_mod_cast (show 1 ≤ r.a.R i from R_pos hx hb i)
  have t := spacing_pos hx
  have hl : r.spacing j ≤ Gen.spacing r.a.w.m r.a.w.n := ell_le (Concrete.hn _) r.a.w.hm
    (v.2.2.2.1.le.trans (sp.1 _ le_rfl).1.1)
  have hp := t.trans_le hl
  have hη := v.2.2.1
  let A := affected (r.a.topBit i) X
  let S := (selections r j p X).image Prod.fst
  have ap : Apart p r.a.η A Prod.fst :=
    (show Apart p r.a.η X Prod.fst from hx.2.2.2.2).mono (Finset.filter_subset _ _)
  have cover (x) (h : x ∈ A) : ∃ z ∈ S, sepDist p x.1 z < R*r.spacing j := by
    obtain ⟨m,k,hk,e⟩ := Finset.mem_filter.mp h
    obtain ⟨z,hz,u⟩ := selected_close hx hb hr hij m e hk
    exact ⟨_,Finset.mem_image_of_mem Prod.fst hz,u.trans_lt (by
      unfold step
      change R*_/_ < _
      nlinarith)⟩
  have r0 : 0 < R := zero_lt_one.trans_le g
  refine (count_near hη (by positivity) ap cover).trans ?_
  refine mul_le_mul (Nat.cast_le.mpr Finset.card_image_le) ?_ (sq_nonneg _) (by positivity)
  rw [scaleCost,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have a := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*R by positivity)) hη.le
  change 4*(R*_)/_+5 ≤ _*R
  rw [← mul_assoc 4 R]
  linarith [show 4*R*Gen.spacing r.a.w.m r.a.w.n/r.a.η =
    4*Gen.spacing r.a.w.m r.a.w.n/r.a.η*R by ring]

lemma trim_early {a : Params} {U : Correction} (hu : a.Thin U) (hb : 1 < a.B)
    (h : i ≤ j) (p : Period) (X : Cloud) :
    (Concrete.run a U).U i p (keepBits (a.topBit j) X) = (Concrete.run a U).U i p X := by
  change Concrete.trajectory a U i _ _ = Concrete.trajectory a U i _ _
  rw [Concrete.old_U hu hb i p (keepBits _ X),Concrete.trim
    (monotone_nat_of_le_succ (Concrete.top_mono hb) h),← Concrete.old_U hu hb]

lemma delta_bits (hx : r.admissible j p X) (v : r.a.Valid) (sp : r.Spaced j)
    (inp : r.Input j) (avail : Concrete.Available r.a) (hr : LargeR r.a) (ch : cheap r.a)
    (trim : ∀ i k, i ≤ k → r.U i p (keepBits (r.a.topBit k) X) = r.U i p X) (hi : i < j) :
    let U := r.U (i+1) - r.U i
    |U p X - U p (X.image zero)| ≤ (selections r j p X).card * (1/2:ℝ)^(i+1) := by
  intro U
  have u : opBound r.a.η (r.a.radius i) U 1 (r.a.drift i) := inp.2 i hi 1 le_rfl (by decide)
  have hp : r.a.radius i ≤ p.L := by
    rw [hx.1]
    exact (avail j _ (sp.1 j le_rfl).1).2 _ hi
  have z := mask_bound u hp hx.2.2.2.2 (fun _ h => (hx.2.2.2.1 _ h).1) v.2.2.1 (r.a.topBit (i+1))
  have e : U p (keepBits (r.a.topBit (i+1)) X) = U p X := by
    simp only [U,Pi.sub_apply,trim (i+1) (i+1) le_rfl,trim i (i+1) (Nat.le_succ _)]
  rw [e] at z
  refine z.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (ch i) (Nat.cast_nonneg _)))
  have l := affected_le hx v sp hr (show i+1 ≤ j from hi)
  linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ r.a.drift i from (exp_pos _).le)]

theorem zero_correction : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → ∀ p X, r.admissible j p X →
      |r.U j p X - r.zeroBit j p X| ≤ (selections r j p X).card := by
  intro w
  filter_upwards [cheap_eventually w,large_R w,Concrete.available w] with a ch hr av
  intro _ v _ U hu j inp sp p X hx
  let r := Concrete.run a U
  let S := ((selections r j p X).card:ℝ)
  have hs : 0 ≤ S := Nat.cast_nonneg _
  have t (i k) (e : i ≤ k) := trim_early hu v.2.2.2.2.2.2.2.2.2.2.2.2.1 e p X
  have bound (i) (h : i ≤ j) :
      |r.U i p X - r.U i p (X.image zero)| ≤ S*(1-(1/2:ℝ)^i) := by
    induction i with
    | zero =>
      change |U p X - U p (X.image zero)| ≤ _
      rw [hu.2.1 p X]
      rw [show X.image zero = X.image (fun a => (a.1,(∅:Bits))) from rfl]
      simp
    | succ i ih =>
      have l := delta_bits (r := r) hx v sp inp av hr ch t h
      dsimp only [Pi.sub_apply] at l
      have a := ih (Nat.le_of_succ_le h)
      change |r.U (i+1) p X - r.U i p X - (r.U (i+1) p (X.image zero) - r.U i p (X.image zero))| ≤
        S*(1/2:ℝ)^(i+1) at l
      rw [pow_succ] at l ⊢
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp l).1,(abs_le.mp l).2]
  exact (bound _ le_rfl).trans (mul_le_of_le_one_right hs (sub_le_self _ (by positivity)))

end Orient.Rec
