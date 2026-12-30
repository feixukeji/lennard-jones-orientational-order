import SunHu.Crowding

/-! Explicit form of the witness in §1.1, including bounded Borel
regions, every finite local count moment and rotational symmetry. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace SunHu

def Moments.All (P : Measure Config) :=
  ∀ B : Set Plane, MeasurableSet B → Bornology.IsBounded B →
    ∀ k : ℕ, Integrable (fun X : Config => ((X.meas B).toReal)^k) P

theorem Moments.local_moments {p : Powers} {P : Measure Config} {β μ : ℝ}
    (g : GibbsState p.m p.n β μ P) (s : Stationary P) (hb : 0 < β) : Moments.All P := by
  let := g.prob
  intro B m b k
  obtain ⟨R,e⟩ := b.subset_closedBall 0
  obtain ⟨z,u,_,h⟩ := Spec.square_enclosure ⟨B,m,R,e⟩
  let n := ⌈u⌉₊
  have inside : B ⊆ {x : Plane | x + -z ∈ Local.square 0 n} := by
    intro x hx i
    obtain ⟨l,r⟩ := h hx i
    simp only [PiLp.add_apply,PiLp.neg_apply,PiLp.zero_apply,zero_add]
    have un : u ≤ (n:ℝ) := Nat.le_ceil u
    constructor <;> linarith
  have mp (y) : MeasurePreserving (Config.shift y) P P :=
    ⟨Config.measurable_shift' _,s.shift _⟩
  have lp (i j : ℕ) : MemLp (fun X => N (X.shift (-grid i j))) (k:ℝ≥0∞) P :=
    (unit_moments (p:=p) g s hb k).comp_measurePreserving (mp _)
  have c : MemLp (Count n) (k:ℝ≥0∞) P := by
    rw [funext (count_as_sum n)]
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => lp i j
  have v := c.comp_measurePreserving (mp (-z))
  have l : MemLp (fun X : Config => (X.meas B).toReal) (k:ℝ≥0∞) P := by
    exact v.mono' (Config.measurable_meas_set (B:=fun _ : Config => B) measurable_id
      (measurable_snd m)).ennreal_toReal.aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
        have a : X.meas B ≤ (X.shift (-z)).meas (tile n).carrier := by
          rw [X.meas_shift_set (tile n).borel]
          exact measure_mono inside
        rw [Window.card] at a
        simpa only [Function.comp_apply,Count,ENNReal.toReal_natCast] using
          ENNReal.toReal_mono (ENNReal.natCast_ne_top _) a)
  by_cases kp : k = 0
  · subst k
    simp
  · simpa only [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      using l.integrable_norm_pow kp

/-- The outer interaction series is absolutely summable at every
location on a single full-measure set. -/
def AbsoluteField (p : Powers) (P : Measure Config) :=
  ∀ᵐ X ∂P, ∀ z : Plane, Summable (fun y : X.1 => |p.potential ‖z-y.val‖|)

def Witness (p : Powers) (q β μ C c : ℝ) (P : Measure Config) :=
  Spec.BorelDLR p β μ P ∧ Stationary P ∧ Moments.All P ∧ AbsoluteField p P ∧
    P.map (rotate (Real.pi/2)) ≠ P ∧
    ∃ a d : ℝ,
      Tendsto (corr P (h (p.spacing μ) q)) (Bornology.cobounded Plane) (𝓝 (a:ℂ)) ∧
      Tendsto (numberCorr P) (Bornology.cobounded Plane) (𝓝 d) ∧
      c ≤ d ∧ 1 - C/β ≤ a/d ∧ a/d ≤ 1 ∧
      0 < (∫ X, N X ∂P) ∧
      1 - C/β ≤ ‖∫ X, h (p.spacing μ) q X ∂P‖ / (∫ X, N X ∂P)

theorem OrderAt.witness {p : Powers} {q β μ C c : ℝ}
    (a : OrderAt p q β μ C c) (hp : 0 < β) (big : C < β) :
    ∃ P, Witness p q β μ C c P := by
  obtain ⟨P,g,s,t⟩ := a
  let := g.prob
  have i := (count_L2 (p:=p) g s hp).integrable (by norm_num)
  refine ⟨P,Spec.bounded_dlr (p:=p) g s hp,s,Moments.local_moments (p:=p) g s hp,
    ?_,broken s i (l:=p.spacing μ) (q:=q) ?_,t⟩
  · exact (Cutoff.root_decay (p:=p) g s hp).mono fun X e z =>
      (Cutoff.Decays.vsum X e z).abs
  · obtain ⟨_,_,_,_,_,_,_,_,ratio⟩ := t
    intro e
    rw [e,norm_zero,zero_div] at ratio
    linarith [(div_lt_one hp).mpr big]

def FullConclusion : Prop :=
  ∀ (p : Powers) (lo hi : ℝ), p.e < lo → lo ≤ hi →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q ∈ Set.Ioc (0:ℝ) q₀,
      ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ C < β₀ ∧
        ∀ β ≥ β₀, ∀ μ ∈ Set.Icc lo hi, ∃ P, Witness p q β μ C c P

theorem full_of_theorem11 (h : Theorem11) : FullConclusion := by
  intro p lo hi g ord
  obtain ⟨u,hu,r⟩ := h p lo hi g ord
  refine ⟨u,hu,?_⟩
  intro q hq
  obtain ⟨C,c,b,hC,hc,hb,a⟩ := r q hq
  refine ⟨C,c,max b (C+1),hC,hc,lt_max_of_lt_right (by linarith),?_⟩
  intro β e μ m
  have be := (le_max_left _ _).trans e
  exact (a β be μ m).witness (hb.trans_le be) (by linarith [le_max_right b (C+1)])

end SunHu
