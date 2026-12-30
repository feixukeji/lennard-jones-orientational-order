import Orient.Swap.Str.Coordinates
import Orient.Swap.Str.Steps

/-! Numerical part of (oneexchange). The coefficient of βλ² is fixed
at knob 15; C only pays the tails and normalization. -/
noncomputable section
open Set Filter MeasureTheory Orient.Concrete
namespace Orient.Swap.Str

def meanFactor (N D : ℝ) := 400*D^2*(80*N)+100
def feeFactor (N D : ℝ) := 2*(80*40*N^2*meanFactor N D)

structure Allowance (a : Params) : Prop where
  large : 8 ≤ a.C
  pos : 0 < a.C₁
  n : 0 < a.Nstar
  pay : feeFactor a.Nstar a.C₁ ≤ a.rateCost

lemma allowance (w : Window) : ∀ᶠ a in table w, Allowance a := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  have f := after (by decide : 15 < 26) (fun g => feeFactor ⌈g 12⌉₊ (g 13))
    (by intro g j hj x; simp [Function.update_of_ne (by omega : 12 ≠ j),
      Function.update_of_ne (by omega : 13 ≠ j)])
  filter_upwards [f,knobs_large (by decide : 23 < 26) 8,
    knobs_large (by decide : 13 < 26) 0,knobs_large (by decide : 12 < 26) 0]
    with g e c d n
  exact .of_forall fun _ _ _ => ⟨c.le,d,Nat.ceil_pos.mpr n,e.le⟩

variable {a : Params} {j k R : ℕ}

lemma rounded (x y : ℕ) (h : 0 < x / y) : x ≤ 2*y*(x/y) := by
  have p : 0 < y := (Nat.div_pos_iff.mp h).1
  have t := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (x/y))
  nlinarith only [t,Nat.mul_le_mul_left y h]

lemma width_lower (p : 0 < width R k) :
    (R:ℝ) ≤ 40*(1+(k:ℝ))^2*width R k := by
  exact_mod_cast (rounded R (20*(1+k)^2) p).trans_eq (by unfold width; ring :
    2*(20*(1+k)^2)*(R/(20*(1+k)^2)) = 40*(1+k)^2*width R k)

lemma mesh_bounds (p : 0 < mesh a R k) :
    (R:ℝ) ≤ 80*a.Nstar*(1+(k:ℝ))^4*mesh a R k ∧
    (mesh a R k:ℝ)*(a.Nstar*(1+(k:ℝ))^2) ≤ width R k := by
  have u : (width R k:ℝ) ≤ 2*((a.Nstar:ℝ)*(1+(k:ℝ))^2)*mesh a R k := by
    exact_mod_cast rounded (width R k) (a.Nstar*(1+k)^2) p
  refine ⟨(width_lower (p.trans_le (mesh_le ..))).trans
    ((mul_le_mul_of_nonneg_left u (by positivity)).trans_eq (by ring)),?_⟩
  exact_mod_cast Nat.div_mul_le_self (width R k) (a.Nstar*(1+k)^2)

lemma test_size (A : Allowance a) (p : 0 < mesh a (a.R j) k) :
    testSize a j k ^ 2 ≤ a.C₁^2*a.lam^2*(80*a.Nstar*(1+(k:ℝ))) := by
  have n : 1 ≤ (a.Nstar:ℝ) := by exact_mod_cast A.n
  let u := (a.R j:ℝ)/mesh a (a.R j) k
  have d : u ≤ (80*a.Nstar*(1+(k:ℝ)))^4 := by
    refine ((div_le_iff₀ (by positivity : 0 < (mesh a (a.R j) k:ℝ))).mpr
      (mesh_bounds p).1).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by decide)) (by positivity)
  have e : (u^(1/8:ℝ))^2 ≤ 80*a.Nstar*(1+(k:ℝ)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul,← Real.rpow_mul_natCast (by unfold u; positivity),
      show (1/8:ℝ)*((2*4:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    exact d
  rw [testSize,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left e (by positivity)

lemma absorb_metric {w m N t c rate : ℝ}
    (hw : 0 < w) (_hr : 0 ≤ rate) (hc : 0 < c)
    (hm : 0 ≤ m*(N*t^2)) (cut : m*(N*t^2) ≤ w)
    (r : rate*w^2 ≤ c/6416*N^2*t^2) (ht : 1 ≤ t) :
    rate*(802*m^2) ≤ c/8 := by
  have h : t^2 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
  have e := r.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have g := mul_le_mul_of_nonneg_right e (sq_nonneg m)
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm cut 2) hc.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hw)
  linarith only [g,k]

lemma absorb_mean {w R t N D c rate tail b C B A : ℝ}
    (hw : 0 < w) (ht : 1 ≤ t) (hn : 0 ≤ N) (hb : 0 ≤ B)
    (hc : c ≤ 1) (hr : 0 ≤ rate)
    (r : rate*w^2 ≤ c/6416*N^2*t^2)
    (l : R ≤ 40*t^2*w)
    (m : b ≤ 80*R*w*(B*t*meanFactor N D))
    (p : feeFactor N D ≤ A) (big : 8 ≤ C)
    (e : tail ≤ C/8*t^7) :
    rate*b+tail+3*Real.log 2/2 ≤ (C + A*B)*t^7/2 := by
  have f : 0 ≤ meanFactor N D := by unfold meanFactor; positivity
  have g : rate*w^2 ≤ N^2*t^2 :=
    r.trans (by rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) (by linarith))
  have a : 0 ≤ feeFactor N D := by unfold feeFactor; positivity
  have q : rate*b ≤ (A*B)*t^7/2 := by
    calc
      _ ≤ rate*(80*(40*t^2*w)*w*(B*t*meanFactor N D)) :=
        mul_le_mul_of_nonneg_left (m.trans (by gcongr)) hr
      _ = rate*w^2*(80*40*t^3*B*meanFactor N D) := by ring
      _ ≤ N^2*t^2*(80*40*t^3*B*meanFactor N D) := by gcongr
      _ = (feeFactor N D*B)*t^5/2 := by unfold feeFactor; ring
      _ ≤ _ := by have := a.trans p; gcongr; norm_num
  have k : 8 ≤ C*t^7 := big.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  linarith only [q,e,k,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

variable {both : Bool} {M H K : ℝ} {m n : ℕ}

theorem price_of_energy {p : Period} {ν : Channel} {l : ℝ} (A : Allowance a)
    (F : Coordinates a j (m+1) both)
    (sub : strips (a.R j) (m+1) both ⊆ region (a.R j) n)
    (L : Laws (region (a.R j) n) M)
    (src : HasEntropy (L.source.map F.white.project) H)
    (ideal : HasEntropy (L.ideal.map F.white.project) K)
    (hb : 0 < a.β) (hl : 0 < a.lam) (hk : m+1 ≤ last a j)
    (sel : ∀ᵐ z ∂L.source, ∃ X, regularity a j X (motion (a.R j) l p ν) ≠ 0 ∧
      z = cut (region (a.R j) n) (field a j l p ν X))
    (avg : ∀ D ∈ F.blocks, (∫ z, ‖mean D z‖^2 ∂L.ideal) ≤ a.β*a.lam^2*(1+(↑(m+1:ℕ):ℝ)))
    (T : Pass (F.slice sub L src ideal)) (J : Plan (F.slice sub L src ideal))
    {c rate tail : ℝ} (hc : c ∈ Ioc (0:ℝ) 1) (hr : 0 ≤ rate)
    (r : rate*(width (a.R j) (m+1):ℝ)^2 ≤ c/6416*(a.Nstar:ℝ)^2*(1+(↑(m+1:ℕ):ℝ))^2)
    (t : tail ≤ a.C/8*(1+(↑(m+1:ℕ):ℝ))^7)
    (e : T.Energy J rate tail) {E : ℝ}
    (cost : expense a*(1+(↑(m+1:ℕ):ℝ))^7 ≤ E) : Price T J c E := by
  have hm := F.mesh_pos
  have hw := hm.trans_le (mesh_le ..)
  have w : 0 < (width (a.R j) (m+1):ℝ) := by positivity
  have pR : 0 < a.R j := hw.trans_le (Nat.div_le_self _ _)
  have pos : 0 < testSize a j (m+1) := by have := A.pos; unfold testSize; positivity
  have bd := F.cost sub L src ideal hb (Finset.mem_Icc.mpr ⟨by omega,hk⟩) pos sel avg
  have ht : (1:ℝ) ≤ 1+(↑(m+1:ℕ):ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨rate,tail,hr,e,absorb_metric w hr hc.1 (by positivity) (mesh_bounds hm).2 r ht,?_⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right cost (by norm_num))
  rw [expense,mul_assoc a.rateCost]
  refine absorb_mean w ht (Nat.cast_nonneg _) (by positivity) hc.2 hr r (width_lower hw)
    (bd.trans ?_) A.pay A.large t
  have count : ((strips (a.R j) (m+1) both).card:ℝ) ≤
      80*(a.R j:ℝ)*width (a.R j) (m+1) := by exact_mod_cast strips_card pR both
  refine mul_le_mul count ?_ (by positivity) (by positivity)
  have g := mul_le_mul_of_nonneg_left (test_size A hm) (by positivity : 0 ≤ 400*a.β)
  unfold meanFactor
  linarith only [g]

end Orient.Swap.Str
