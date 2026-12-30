import Order.BulkTransfer
import Order.PairPricing

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

private lemma pair_weight_budget {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : Ω → Patch} {u : Lattice} {X M : ℝ} (hu : u ≠ 0) (le : X ≤ M)
    (pay : Budget μ (fun z => ‖Q z u‖^2) (X*‖pt u‖^2)) :
    Budget μ (fun z => pairWeight u (Q z)) M := by
  have pos : 0 < ‖pt u‖ := zero_lt_one.trans_le (Mod.tri_le hu 1)
  unfold pairWeight
  refine ⟨pay.1.div_const _,?_⟩
  rw [integral_div,div_le_iff₀ (pow_pos pos 2)]
  exact pay.2.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))

private lemma pair_shift_linear (a : Params) (l : ℝ) (u : Lattice) (q : Patch) :
    ∃ f : Patch →ₗ[ℝ] ℝ, ∀ h : Patch, h 0 = 0 → pairShift a l u h q = f h := by
  let L := fderiv ℝ (Mod.pairJoint a) (triPoint l u,q u)
  let E : Patch →ₗ[ℝ] Plane := LinearMap.proj u
  exact ⟨L.toLinearMap.comp ((LinearMap.inl ℝ Plane Plane).comp E),fun _ _ => rfl⟩

private lemma pair_shift_continuous {a : Params} {l : ℝ} {u : Lattice}
    (reg : ∀ q : Plane, ContDiffAt ℝ 2 (Mod.pairJoint a) (triPoint l u,q))
    {m : ℕ} (Q : Vec m → Patch) (sm : ∀ v, ContDiff ℝ 6 (fun z => Q z v)) (h : Patch) :
    Continuous (fun z => pairShift a l u h (Q z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have df := ((reg (Q z u)).fderiv_right (m := 1) (by norm_num)).continuousAt
  have along := df.comp (f := fun x => (triPoint l u,Q x u))
    (continuousAt_const.prodMk (sm u).continuous.continuousAt)
  exact along.clm_apply continuousAt_const

set_option maxHeartbeats 2500000 in
theorem pair_bulk (w : Window) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ B : ℝ → ℝ, ∀ᶠ a in table w, ∀ r : Run, r.a = a →
    ∀ j, r.Input j → a.Valid → let l := r.spacing j
    l ∈ interval a.w → l ≤ 1 →
    ∀ {b : Record} {p : Period} {y : b.Space} {C t R T : ℝ}
      {G : Net b p y l a.analytic} {k n : ℕ} {v : Copies b},
    G.bounds false c C (G.smoothEnergy false a (r.U j) R T v n) → 0 < C →
    ∀ P : MassPath (G.lattice (G.smoothEnergy false a (r.U j) R T v n) a k
      (testsAt r j p b y)), 0 < t → (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
    b.K = univ.image (fun i => p.wrap (b.pin i)) → Buffered a p b y l → r.reference j p →
    p.L ≤ 16*2^n → R ≤ 2^n/(2*l) → ∀ {L : ℕ} {C' : ℝ},
    Mod.Valid a (r.U j) l e C' L → a.M j ≤ L → 8*2^(r.a.topBit j) ≤ L →
    ∀ i : Vib.Sites L, ∀ θ : G.Angles, G.balanced θ →
    ∀ V : Finset Lattice, 0 ∉ V →
    let μ := probability (P.energy t)
    let ν := Mod.measure (regularBase a (r.U j) (r.a.topBit j) l k (M := L)) t
    let bulk := fun z => ∑ u ∈ V, pairShift a l u pt (torusPatch i z)
    Integrable bulk ν ∧
    |(∫ z, G.offsetPairs a θ V z ∂μ) - areaSlope b p y l a.analytic*(∫ z, bulk z ∂ν)| ≤
      B a.deepFactor*(G.rotationCost θ + b.depth p l y) := by
  obtain ⟨K,hK,transfer⟩ := bulk_transfer w hc he
  obtain ⟨B,hB,pricing⟩ := pair_pricing w
  obtain ⟨D,_,third⟩ := Mod.lattice_third
  let M := 1+8/c+32/e
  have hm : 1 ≤ M := (le_add_of_nonneg_right (by positivity : 0 ≤ 8/c)).trans
    (le_add_of_nonneg_right (by positivity))
  have left : 8/c ≤ M := (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (by positivity))
  have right : 32/e ≤ M := le_add_of_nonneg_left (by positivity)
  let A (x : ℝ) := 2*B*M*(20000+(K x+chartCharge 500))
  refine ⟨fun x => D*A x,?_⟩
  filter_upwards [transfer,pricing,Mod.pair_regular w (base_pos w),half_margin w,
    analytic_range w,tight_range w,deep_range w] with a tr price reg half small tc ge
  intro r eq j inp val l mem hi b p y C t R T G k n v bound hC P ht card pin fixed ok
    ref width big L C' valid le top i θ bal V nz μ ν bulk
  have low : baseLength w ≤ l := by
    have hw : l ∈ interval w := half.1 ▸ mem
    linarith only [base_le hw,base_pos w]
  have hl := (base_pos w).trans_le low
  have mp := zero_lt_one.trans_le hm
  have ap : 0 < A a.deepFactor := by
    have := hK a.deepFactor (by linarith only [ge])
    have := chartCharge_pos 500
    unfold A
    positivity
  let X := G.rotationCost θ + b.depth p l y
  have dep : 0 ≤ b.depth p l y := by unfold Record.depth; positivity
  have xn : 0 ≤ X := add_nonneg (G.rotationCost_nn θ) dep
  let α := areaSlope b p y l a.analytic
  let S (u : Lattice) (z : InputVec b) := ∑ s ∈ G.deepSet u, G.pairOffset a θ s u z
  let J (u : Lattice) (z : Vec (Mod.dim L)) := pairShift a l u pt (torusPatch i z)
  have layer := tr r eq j inp val mem hi bound hC P ht card pin fixed ok ref width big
    valid le top i θ bal
  have each (u : Lattice) (hu : u ∈ V) : Integrable (S u) μ ∧ Integrable (J u) ν ∧
      |(∫ z, S u z ∂μ) - α*(∫ z, J u z ∂ν)| ≤ (‖pt u‖^3)⁻¹*(A a.deepFactor*X) := by
    have ne := ne_of_mem_of_not_mem hu nz
    let H := ‖pt u‖
    let W := B/H^6
    have one : 1 ≤ H := Mod.tri_le ne 1
    have hp := zero_lt_one.trans_le one
    have wn : 0 ≤ W := by unfold W; positivity
    have len : (hex u:ℝ) ≤ 4*H := by
      unfold H
      linarith only [route_length u,norm_nonneg (pt u)]
    have rad : baseLength w ≤ ‖triPoint l u‖ := low.trans (Mod.tri_le ne l)
    have step := layer (G.deepSet u) (G.deep_active hl fixed card ne) (hex u) H 500 W M
      one len (by norm_num) wn hm (fun _ deep => mem_filter.mpr ⟨mem_univ _,deep⟩)
      (pairShift a l u) (pairWeight u)
    obtain ⟨gi,bi,pay⟩ := step (fun q _ => pair_shift_linear a l u q)
      (fun {_} Q _ sm h _ => pair_shift_continuous (reg _ rad) Q sm h)
      (by
        intro h _ d hd size q _
        have est := price l mem u ne h d hd (size u le_rfl) q
        exact ⟨est.1,fun q' _ g hg gap => est.2 q' g hg (gap u le_rfl)⟩)
      (fun s _ => pair_weight_budget (Q := G.naturalRead s) ne left
        (relative_budget bound hc hC P ht s u))
      (fun i' => pair_weight_budget (Q := torusPatch i') ne right
        (valid.relative_budget (r.a.topBit j) k ht i' u))
    have patch := G.pair_patch_sum hl hi small.1 tc fixed pin θ ne (G.deepSet u)
      (fun _ hs => (mem_filter.mp hs).2)
    have size : (∑ s ∈ G.deepSet u, G.patchBill θ s (hex u)) ≤ 20000*H^3*X :=
      patch.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dep) (by positivity))
    refine ⟨gi,bi,pay.trans ?_⟩
    change 2*W*M*((∑ s ∈ G.deepSet u, G.patchBill θ s (hex u)) +
      (K a.deepFactor+chartCharge 500)*H^3*X) ≤ (H^3)⁻¹*(A a.deepFactor*X)
    refine (mul_le_mul_of_nonneg_left (add_le_add size le_rfl)
      (by positivity : 0 ≤ 2*W*M)).trans_eq ?_
    rw [← add_mul,← add_mul]
    unfold W A
    field_simp
  refine ⟨integrable_finsetSum V (fun u hu => (each u hu).2.1),?_⟩
  change |(∫ z, ∑ u ∈ V, S u z ∂μ) - α*(∫ z, ∑ u ∈ V, J u z ∂ν)| ≤ D*A a.deepFactor*X
  rw [integral_finsetSum V (fun u hu => (each u hu).1),
    integral_finsetSum V (fun u hu => (each u hu).2.1),mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun u hu => (each u hu).2.2).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (third V nz) (mul_nonneg ap.le xn)).trans_eq
    (mul_assoc D (A a.deepFactor) X).symm

end Orient.Vib.Pinned.Net
