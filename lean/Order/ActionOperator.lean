import Order.ActionDensity
import Order.ActionAverage

/-! The actual signed integral defines a Lipschitz family on the Banach
space of bounded sector functions. All constants here may depend on p. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Action
open Swap.Jet Concrete

variable {r : Run} {p : Period} {j : ℕ} {t s K M N : ℝ} {w : Cloud → ℝ}

abbrev Term (r : Run) (j : ℕ) := Cloud → Cloud → Patch → ChangeSample r j → ℝ

def finiteTerms (r : Run) (j : ℕ) (p : Period) (F : Term r j) :=
  ∀ C D, r.sectorOK j p (C ∪ D) → Disjoint C D → ∀ f : r.labels j C,
    Measurable (F C D f.val) ∧ Integrable (F C D f.val) (ActionMeasure.changes r j p)

lemma linear {F G : Term r j} (hf : finiteTerms r j p F) (hg : finiteTerms r j p G)
    (c : ℝ) :
    let S := summed r j p (ActionMeasure.changes r j p)
    S (c • F + G) = c • S F + S G := by
  intro S
  funext X
  have : ∀ D : Cloud, Fintype (r.labels j (X \ D)) :=
    fun D => @Fintype.ofFinite _ (labels_finite ..)
  simp only [S,summed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tsum_fintype]
  by_cases ok : r.sectorOK j p X
  case neg => simp only [ite_eq_right ok,mul_zero,add_zero]
  simp only [ite_eq_left ok,← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  refine congrArg (· / (r.a.R j:ℝ)^2) (Finset.sum_congr rfl fun D hd =>
    Finset.sum_congr rfl fun f _ => ?_)
  have q : r.sectorOK j p (X \ D ∪ D) := by
    rwa [Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hd)]
  have a := (hf _ _ q Finset.sdiff_disjoint f).2
  have b := (hg _ _ q Finset.sdiff_disjoint f).2
  rw [integral_add (a.const_mul c) b,integral_const_mul]

lemma signed_linear {g : Cloud → ℝ} (a : finiteTerms r j p (actionTerm r j p t w))
    (b : finiteTerms r j p (actionTerm r j p t g)) (c : ℝ) :
    signedAction r j p t (c • w + g) = c • signedAction r j p t w + signedAction r j p t g := by
  have e : actionTerm r j p t (c • w + g) = c • actionTerm r j p t w + actionTerm r j p t g := by
    funext C D f x
    simp only [actionTerm,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  change summed r j p (ActionMeasure.changes r j p) (actionTerm r j p t (c • w + g)) = _
  rw [e]
  exact linear a b c

lemma change_eq (a : finiteTerms r j p (actionTerm r j p t w))
    (b : finiteTerms r j p (actionTerm r j p s w)) :
    summed r j p (ActionMeasure.changes r j p) (density r j p true t s w) =
      signedAction r j p t w - signedAction r j p s w := by
  have e : density r j p true t s w = (-1:ℝ) • actionTerm r j p s w + actionTerm r j p t w := by
    funext C D f x
    simp only [density,combine,↓reduceIte,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,linear b a,neg_one_smul,add_comm,← sub_eq_add_neg]
  rfl

lemma changes_finite (r : Run) (j : ℕ) (p : Period) :
    IsFiniteMeasure (ActionMeasure.changes r j p) := by
  have : IsFiniteMeasure (volume.restrict p.domain) := isFiniteMeasure_restrict.mpr p.domain_lt_top.ne
  have : IsFiniteMeasure (reference (r.a.topBit j+1) p.domain) := reference_finite _ p.domain_lt_top.ne
  unfold ActionMeasure.changes
  infer_instance

def integration (r : Run) (j : ℕ) (p : Period) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ w M, sectorBound r j p w M →
    finiteTerms r j p (actionTerm r j p t w) ∧
    ((∀ X, 0 ≤ w X) → ∀ X,
      signedAction r j p t w X = action r j p t (if r.sectorOK j p X then X else ∅) w)

theorem operator (η : 0 < r.a.η) (hc : Central r j p) (hi : r.Input j)
    (low : r.a.minL j ≤ p.L) (large : 10+r.a.η ≤ p.L)
    (coef : coefficientBounds r j p) (int : integration r j p) :
    boundedAction r j p (signedAction r j p) := by
  refine ⟨fun t ht f g M N a b c =>
    signed_linear (int t ht f M a).1 (int t ht g N b).1 c,
    fun t ht w M b => (int t ht w M b).2,?_⟩
  obtain ⟨K,kn,est⟩ := coef
  have control : coefficientControl r j p K := est
  obtain ⟨N,hn,src,dst⟩ := action_energy η hi low large
  obtain ⟨_,_,words⟩ := sector_partials (j := j) (p := p) η
  let μ := ActionMeasure.changes r j p
  have : IsFiniteMeasure μ := changes_finite ..
  obtain ⟨L,hl,avg⟩ := average (j := j) (p := p) η μ
  let H := L * (2^7 * (2^7 * (K*N) * N))
  refine ⟨H,by unfold H; positivity,fun w M hw t ht => ?_⟩
  have mn := (abs_nonneg _).trans (hw.1 ∅)
  have a := (int t ht w M hw).1
  have both (s) (hs : s ∈ Icc (0:ℝ) 1) (b) :
      sectorBound r j p (summed r j p μ (density r j p b t s w)) (H*price b t s*M) := by
    have cost := price_nonneg b t s
    rw [show H*price b t s*M = L*(2^7*(2^7*(K*price b t s*(N*M))*N)) by unfold H; ring]
    apply avg _ _ (by positivity)
    intro C D hx dis f
    refine ⟨?_,density_regular control kn η hc hx dis f ht hs b
      ((words _ _).2 src) ((words _ _).2 (dst w M hw)) mn⟩
    cases b
    · exact (a C D hx dis f).1
    exact (a C D hx dis f).1.sub (((int s hs w M hw).1 C D hx dis f).1)
  constructor
  · have e := both t ht false
    rw [show price false t t = 1 from rfl,mul_one] at e
    exact e
  intro s hs
  have e := both s hs true
  rw [show μ = ActionMeasure.changes r j p from rfl,change_eq a (int s hs w M hw).1] at e
  exact e

end Orient.Evo.Action
