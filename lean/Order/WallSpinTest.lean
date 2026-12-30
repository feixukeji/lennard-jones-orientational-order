import Order.SpinWall

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

lemma spin_score {b : Record} {p : Period} {y : b.Space} {l q : ℝ} {m : ℕ}
    (G : Net b p y l q) (a : Params) (n : ℕ) (θ : G.Angles) (u : InputVec b)
    (I : Finset (TestIndex b m)) (J : Finset (Fin b.free)) (d : TestType m)
    (mem : ∀ i ∈ J, (i,d) ∈ I) :
    let D (i : TestIndex b m) := if i ∈ J.image (fun j => (j,d)) then
      (G.physicalOp (G.toFrames θ) a i - G.operator a i) u else 0
    G.wallScore a n I D = (fun z => ∑ i ∈ J, G.wallSpin a θ n (i,d) z u) ∧
      ∀ W : TestIndex b m → ℝ, (∑ i ∈ I, W i*‖D i‖^2) =
        ∑ i ∈ J, W (i,d)*‖(G.physicalOp (G.toFrames θ) a (i,d)-G.operator a (i,d)) u‖^2 := by
  intro D
  let e (j : Fin b.free) : TestIndex b m := (j,d)
  have sub : J.image e ⊆ I := image_subset_iff.mpr mem
  have inj : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have eq (j) (hj : j ∈ J) :
      D (e j) = (G.physicalOp (G.toFrames θ) a (e j) - G.operator a (e j)) u :=
    ite_eq_left (mem_image_of_mem e hj)
  have off (i) (hi : i ∉ J.image e) : D i = 0 := ite_eq_right hi
  constructor
  · funext z
    rw [wallScore,← sum_subset sub (fun i _ h => by rw [off _ h,map_zero]),
      sum_image inj.injOn]
    exact sum_congr rfl fun j hj => by rw [eq j hj]; rfl
  intro W
  rw [← sum_subset sub (fun i _ h => by rw [off _ h]; simp),sum_image inj.injOn]
  exact sum_congr rfl fun j hj => by rw [eq j hj]

set_option maxHeartbeats 750000 in
theorem wall_spin_test :
    ∃ K > 0, ∀ {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
      {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ},
      G.bounds false c C F → 0 < c → 0 < C → 0 < a.b → 1 ≤ a.β →
      (∀ i ∈ I, G.chartAt (G.root i.1) (8*2^i.2.1.val)) →
      ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ θ : G.Angles, ∀ d : TestType m,
      let k := d.1.val
      exp (-((c+t/6)*a.b^2/18432)*a.β*2^k) * wallScale a k * ((2:ℝ)^k)^2 ≤ (spinRate k)^2 →
      ∀ J : Finset (Fin b.free), (∀ i ∈ J, (i,d) ∈ I) → ∀ ρ : ℝ, 0 < ρ →
      (∀ i ∈ J, ρ ≤ G.distance (G.root i)) → ∀ u : InputVec b,
      (∀ i, ‖(flatten b).symm u i‖ ≤ 2) →
      let μ := probability (P.energy t)
      let f := fun z => ∑ i ∈ J, G.wallSpin a θ n (i,d) z u
      MemLp f 2 μ ∧ varianceCost μ f ≤
        (K*spinRate k)^2 * (∑ i ∈ J, G.patchBill θ (G.root i) (4*2^k))/ρ^2 := by
  obtain ⟨B,hB,est⟩ := wall_variance
  refine ⟨√(2*B*55296*16),by positivity,?_⟩
  intro b p y l q c C t F G m I a n bound hc hC hb hβ chart P ht θ d k rate J mem ρ hr deep u
    small μ f
  obtain ⟨eq,bill⟩ := G.spin_score a n θ u I J d mem
  have price := bill (fun i => 2*wallPrice a c t B i)
  let D (i : TestIndex b m) := if i ∈ J.image (fun j => (j,d)) then
      (G.physicalOp (G.toFrames θ) a i - G.operator a i) u else 0
  obtain ⟨var,T,_⟩ := est bound hc hC hb (zero_lt_one.trans_le hβ) chart P ht D
  have h : G.wallScore a n I D = f := eq
  rw [← h]
  refine ⟨T.square,var.trans ?_⟩
  rw [show (∑ i ∈ I, 2*wallPrice a c t B i*‖D i‖^2) = _ from price,mul_pow,
    sq_sqrt (by positivity),mul_sum,sum_div]
  have wnn : 0 ≤ wallScale a k := by unfold wallScale; positivity
  have e := (le_mul_of_one_le_right (mul_nonneg (exp_pos _).le wnn)
    (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))).trans rate
  refine sum_le_sum fun i hi => ?_
  have shift := G.spin_small a θ (i,d) u hβ small hr (deep i hi)
  have pos := G.patchBill_nn θ (G.root i) (4*2^k)
  refine (mul_le_mul_of_nonneg_left shift (by unfold wallPrice; positivity :
    0 ≤ 2*wallPrice a c t B (i,d))).trans ?_
  have z := mul_le_mul_of_nonneg_right e
    (show 0 ≤ 2*B*55296*16*G.patchBill θ (G.root i) (4*2^k)/ρ^2 by positivity)
  unfold wallPrice
  dsimp only [k] at z ⊢
  exact le_trans (le_of_eq (by ring)) (z.trans_eq (by ring))

end Orient.Vib.Pinned.Net
