import Order.StripInterior
import Order.StripOld

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {a : Params} {j n : ℕ} {both : Bool} {X Y : Patch} {B : ℝ}

lemma endpoint_argument (hb : 0 < a.b) (ht : 0 < a.β)
    (pr : speed B) (rs : RefillScale a) (num : Numeric a) (sc : stripScale a B)
    (hw : 0 < width (a.R j) (n+1)) (hk : n+1 ≤ last a j)
    (i : Index a j) (b : ℝ)
    (pos : ∀ v ∈ supplied (a.R j) true false, ‖X v-Y v‖ ≤ 2*size a j)
    (edge : let t := coord (a.R j) (n+1) both ((indices a j).get i).root
      let e := shoulder (a.R j) (n+1)
      ∀ u ∈ Icc (0:ℝ) 1, 2*|u-t| ≤ e → |part u-b| ≤ 2*(4*e)^192) :
    ‖argument a j i (exchange (a.R j) (n+1) both X Y) -
      (b • argument a j i X + (1-b) • argument a j i Y)‖ ≤ endTolerance (a.R j) := by
  let R := a.R j
  let q := (indices a j).get i
  let s : ℕ := 2^q.level
  let g := coord R (n+1) both
  have step : (s:ℝ) ≤ root8 R^6 := scale_root8 rs num (index_spec i).2.2.1
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s from one_le_pow₀ (by decide))
  obtain ⟨big,budget,power⟩ := sc.2 j
  have sp := power _ hk hw
  have cut := (close_shoulder big step hw sp).2
  obtain ⟨u,hu,err⟩ := mixing_error hb ht i X Y _ _ (mix_part R (n+1) both X Y) b
  have near : |g (q.root+u)-g q.root| ≤ 4*(s:ℝ)/width R (n+1) := coord_shift hw hu
  have d := edge _ (coord_unit hw _) ((mul_le_mul_of_nonneg_left near (by norm_num)).trans cut)
  have m : midRoot R q.root := ⟨(index_spec i).1,(index_spec i).2.1⟩
  have bound := pos _ (annulus_mem.mpr (mid_inside m
    (Swap.test_size rs num (index_spec i).2.2.1) hu))
  exact (end_error hb ht hs big pr.1 budget bound err d sp).trans_eq
    (by rw [root8_pow]; rfl)

lemma fixed_argument (hb : 0 < a.b) (ht : 0 < a.β)
    (hw : 0 < width (a.R j) (n+1)) (i : Index a j) (h : ¬ varying a j n both i)
    (safe : ‖argument a j i Y‖ < 1) {price δ ε : ℝ} (nn : 0 ≤ price) :
    Alternative (argument a j i X) (argument a j i Y)
      (argument a j i (exchange (a.R j) (n+1) both X Y)) δ ε price := by
  let t := (indices a j).get i
  let g := coord (a.R j) (n+1) both
  refine motion_identity (g t.root) _ _ _ _ _ _ (coord_unit hw _) ?_ nn safe
  obtain ⟨u,hu,err⟩ := mixing_error hb ht i X Y _ _
    (mix_part (a.R j) (n+1) both X Y) (part (g t.root))
  have eq : g (t.root+u) = g t.root := by_contra fun ne => h ⟨u,hu,ne⟩
  change ‖_‖ ≤ 16*(|part (g (t.root+u))-part (g t.root)| * _)/_ at err
  rw [eq,sub_self,abs_zero,zero_mul,mul_zero,zero_div] at err
  exact sub_eq_zero.mp (norm_le_zero_iff.mp err)

theorem wall_alternative (hb : 0 < a.b) (ht : 0 < a.β)
    (pr : speed B) (rs : RefillScale a) (num : Numeric a) (sc : stripScale a B)
    (hw : 0 < width (a.R j) (n+1)) (hk : n+1 ≤ last a j)
    (i : Index a j)
    (margin : clearance (a.R j) < 1-‖argument a j i Y‖)
    (pos : ∀ v ∈ supplied (a.R j) true false, ‖X v-Y v‖ ≤ 2*size a j)
    (source : varying a j n both i → ‖argument a j i X‖ ≤ 1-1/(a.R j:ℝ)) :
    0 ≤ stripCost B a j n both i X Y ∧
    Alternative (argument a j i X) (argument a j i Y)
      (argument a j i (exchange (a.R j) (n+1) both X Y)) (1/a.R j) (endTolerance (a.R j))
      (stripCost B a j n both i X Y) := by
  have bp := zero_lt_one.trans_le pr.1
  have nn : 0 ≤ stripCost B a j n both i X Y :=
    mul_nonneg (by positivity) (row_nonneg _ _ _)
  refine ⟨nn,?_⟩
  have d := clearance_low (rs.one num j)
  have yg : 1/(a.R j:ℝ) < 1-‖argument a j i Y‖ := (d.1.trans d.2).trans_lt margin
  by_cases varies : varying a j n both i
  · let t := coord (a.R j) (n+1) both ((indices a j).get i).root
    let e := shoulder (a.R j) (n+1)
    rcases lt_or_ge e (min t (1-t)) with inner|near
    · exact interior_argument hb ht pr rs num sc hw hk i margin pos inner
    refine Or.inr (Or.inr (Or.inl ⟨source varies,by linarith,?_⟩))
    have en : 0 ≤ e := by unfold e shoulder root8; positivity
    rcases min_le_iff.mp near with left|right
    · have ed := endpoint_argument (both := both) hb ht pr rs num sc hw hk i 1 pos
        (fun u hu step => (profile_extreme hu en).1
          (by linarith only [step,left,le_abs_self (u-t),en]))
      exact Or.inl (by simpa only [one_smul,sub_self,zero_smul,add_zero] using ed)
    have ed := endpoint_argument (both := both) hb ht pr rs num sc hw hk i 0 pos
      (fun u hu step => (profile_extreme hu en).2
        (by linarith only [step,right,neg_le_abs (u-t),en]))
    exact Or.inr (by simpa only [zero_smul,zero_add,sub_zero,one_smul] using ed)
  exact fixed_argument hb ht hw i varies (by linarith [show 0 ≤ 1/(a.R j:ℝ) by positivity]) nn

end Orient.Swap.Str
