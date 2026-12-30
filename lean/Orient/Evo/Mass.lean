import Orient.Evo.Packing
import Orient.Evo.Install
import Orient.Evo.Incoming

/-! Finiteness and positivity of the coloured partition integral. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

lemma step_unit (x : ℝ) : step01 x ∈ Icc (0:ℝ) 1 := by
  have s (y) : 0 ≤ stepFn y := by unfold stepFn; split <;> positivity
  refine ⟨div_nonneg (s x) (add_nonneg (s x) (s _)),?_⟩
  rcases (add_nonneg (s x) (s (1-x))).eq_or_lt with e|e
  · rw [step01,← e,div_zero]; exact zero_le_one
  · exact (div_le_one e).mpr (le_add_of_nonneg_right (s _))

variable {η : ℝ} {p : Period} {X : Cloud}

lemma hard_unit (η : ℝ) (p : Period) (X : Cloud) : hardFactor η p X ∈ Icc (0:ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr ?_⟩
  exact Finset.prod_le_one₀
    (fun _ _ => Finset.prod_nonneg fun _ _ => (step_unit _).1)
    (fun _ _ => Finset.prod_le_one₀ (fun _ _ => (step_unit _).1) fun _ _ => (step_unit _).2)

lemma hard_zero (hη : 0 < η) (h : ¬ separated p η X) : hardFactor η p X = 0 := by
  unfold separated at h
  push Not at h
  obtain ⟨x,hx,y,hy,n,e⟩ := h
  have u : step01 ((sepDist p x.1 y.1 - η)/η) = 0 := by
    have b := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) hη.le
    simp [step01,stepFn,not_lt.mpr b]
  unfold hardFactor
  rw [Finset.prod_eq_zero hx (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨n.symm,hy⟩) u),
    Real.sqrt_zero]

lemma central_card (p : Period) (X : Cloud) : (p.central (points X)).ncard ≤ X.card := by
  have h : (points X).val.Finite := X.finite_toSet.image Prod.fst
  exact (ncard_le_ncard inter_subset_left h).trans
    ((ncard_image_le (f := Prod.fst) X.finite_toSet).trans_eq (ncard_coe_finset _))

lemma integrate_bounded {k : ℕ} {f : Cloud → ℝ≥0∞} {M : ℝ≥0∞} (fin : M ≠ ⊤)
    (h : ∀ X : Cloud, (∀ x ∈ X, x.1 ∈ p.domain ∧ ∀ i ∈ x.2, i < k) → f X ≤ M) :
    integrate k p.domain f ≠ ⊤ := by
  let m := Fintype.card (Fin k → Bool)
  let b := (m:ℝ)*p.area
  have bp : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) p.area_pos.le
  have w : integrate k p.domain f ≤ M * ENNReal.ofReal (Real.exp b) := by
    have e : Real.exp b = ∑' n : ℕ, b^n/n.factorial := by
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    rw [e,ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (Real.summable_pow_div_factorial _),← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    let D := univ.pi fun _ : Fin n => p.domain
    have hd : MeasurableSet D := MeasurableSet.univ_pi fun _ => p.domain_measurable
    have l : ∀ x ∈ D, ∀ σ : Fin n → Fin k → Bool,
        f (Finset.univ.image (fun i => (x i,(Finset.univ.filter (fun b => σ i b)).image Fin.val))) ≤ M := by
      intro x hx σ
      apply h
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      refine ⟨hx i (mem_univ i),fun u hu => ?_⟩
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
      exact v.isLt
    refine (mul_le_mul_of_nonneg_left (setLIntegral_mono' hd (g := fun _ =>
      ∑ _σ : Fin n → Fin k → Bool, M) (fun x hx => Finset.sum_le_sum
        fun σ _ => l x hx σ)) (by positivity)).trans_eq ?_
    rw [setLIntegral_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    simp only [D,volume_pi_pi,p.domain_volume,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow bp,ENNReal.ofReal_natCast,
      ENNReal.div_eq_inv_mul]
    unfold b
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,mul_pow]
    unfold m
    ac_rfl
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top fin ENNReal.ofReal_ne_top) w

lemma integrate_empty (k : ℕ) (B : Set Plane) (f : Cloud → ℝ≥0∞) :
    f ∅ ≤ integrate k B f := by
  unfold integrate
  refine le_trans ?_ (ENNReal.le_tsum 0)
  have h : (Finset.univ : Finset (Fin 0)) = ∅ := by simp
  simp only [h,Finset.image_empty,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,pow_zero,one_smul,setLIntegral_const,volume_pi_pi,Finset.prod_empty,
    Nat.factorial_zero,Nat.cast_one,inv_one,mul_one,one_mul,le_refl]

variable {r : Run} {j : ℕ}

lemma bits_unit (g : Gates r j) (hp : r.a.minL j ≤ p.L) (hx : r.sectorOK j p X) :
    r.bits j p X X ∈ Icc (0:ℝ) 1 := by
  have u (x) (hx' : x ∈ X) (k) (hk : k ∈ Finset.range (r.a.topBit j+1)) :=
    bit_unit g hp hx hx' (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have n (x) (h : x ∈ X) : 0 ≤ ∏ k ∈ Finset.range (r.a.topBit j+1), r.bit p X x k :=
    Finset.prod_nonneg fun k hk => (u _ h k hk).1
  exact ⟨Finset.prod_nonneg n,Finset.prod_le_one₀ n fun x h =>
    Finset.prod_le_one₀ (fun k hk => (u _ h k hk).1) (fun k hk => (u _ h k hk).2)⟩

lemma smooth_upper {b L β μ : ℝ} {V : Correction} (w : Window)
    (hη : 0 < η) (hb : 0 ≤ β) (hp : L ≤ p.L)
    (reg : Regular η L V) (op : opBound η L V 1 b false) :
    ∃ K : ℝ, ∀ X : Cloud, separated p η X → (∀ x ∈ X, x.1 ∈ p.domain) →
      ∀ S, distinct p η S → (p.central S).ncard ≤ X.card → ∀ n : ℕ, n ≤ X.card →
        β*μ*n - β*p.energy w.m w.n S + V p X ≤ K := by
  obtain ⟨C,hC,e⟩ := energy_lower w p hη
  obtain ⟨N,hN,u⟩ := card_bound p hη
  refine ⟨|β*μ| * N + β*(C*N) + N * |b|,fun X h d S hs l n hn => ?_⟩
  have hn' : (n : ℝ) ≤ N := (Nat.cast_le.mpr hn).trans (u X h d)
  have t := mul_le_mul (le_abs_self (β*μ)) hn' (Nat.cast_nonneg _) (abs_nonneg _)
  have g := mul_le_mul_of_nonneg_left ((e S hs).trans (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr l).trans (u X h d)) hC)) hb
  have v := (le_abs_self _).trans ((correction_bound hp op (reg.1 p) h d).trans
    ((mul_le_mul_of_nonneg_left (le_abs_self b) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (u X h d) (abs_nonneg b))))
  linarith

lemma Z_finite (hη : 0 < r.a.η) (hb : 0 < r.a.β) (input : r.Input j)
    (hp : r.a.minL j ≤ p.L) (g : Gates r j)
    (exit : ∀ i < j, ∀ X, 0 ≤ r.exitRate i p X) : r.Z j p ≠ ⊤ := by
  obtain ⟨reg,_,op⟩ := input.1 j le_rfl
  have o : opBound r.a.η (r.a.minL j) (r.U j) 1 (r.a.budget j) false := by
    rintro (_|q) hq
    · contradiction
    exact op 1 le_rfl (by decide) q hq
  obtain ⟨K,h⟩ := smooth_upper (μ := r.a.μ) r.a.w hη hb.le hp reg o
  apply integrate_bounded (M := ENNReal.ofReal (Real.exp K)) ENNReal.ofReal_ne_top
  intro X d
  by_cases s : separated p r.a.η X
  · have ok : r.sectorOK j p X := ⟨s,fun x hx => ⟨(d x hx).1,
      fun k hk => Nat.le_of_lt_succ ((d x hx).2 k hk)⟩⟩
    have t := h X s (fun x hx => (d x hx).1) _ (distinct_points s) (central_card _ _) _ le_rfl
    have l : 0 ≤ ∑ i ∈ Finset.range j, r.exitRate i p X :=
      Finset.sum_nonneg fun i hi => exit i (Finset.mem_range.mp hi) X
    have q := Real.exp_le_exp.mpr
      (show r.chem j p X + r.smooth j p X ≤ K by unfold Run.chem Run.smooth; linarith)
    exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right
      (mul_nonneg (Real.exp_pos _).le (hard_unit _ _ _).1) (bits_unit g hp ok).2).trans
        ((mul_le_of_le_one_right (Real.exp_pos _).le (hard_unit _ _ _).2).trans q))
  simp [Run.W,hard_zero hη s]

end Orient.Evo
