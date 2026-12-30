import LJLow.Loss

/-!
# The loss at the boundary of a window

`Prm.window_loss`: for a configuration `X` in the box, the sum over the windows `W + x` of the logarithm of the weight of the particles in the
islands inside of the window, minus penalties for the islands which are touched by the window, is at least `|W| log ω(X)` minus the loss.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

lemma l1_sq {M : ℕ} (hM : 0 < M) (c c' : Site) : Cl.l1 (cellSq M c' - cellSq M c) ≤ Cl.l1 (c' - c) := by
  have key : ∀ a b : ℤ, (a / M - b / M).natAbs ≤ (a - b).natAbs := by
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    have k1 : ∀ a b : ℤ, b ≤ a → 0 ≤ a / M - b / M ∧ a / M - b / M ≤ a - b := fun a b hab => by
      constructor
      · have := Int.ediv_le_ediv hM' hab; omega
      · have h1 : a / (M : ℤ) < b / M + 1 + (a - b) := by
          rw [Int.ediv_lt_iff_lt_mul hM']
          have h2 := Int.lt_ediv_add_one_mul_self b hM'
          nlinarith
        omega
    intro a b
    rcases le_total b a with hab | hab
    · have := k1 a b hab; omega
    · have := k1 b a hab; omega
  unfold Cl.l1 cellSq
  exact Nat.add_le_add (key _ _) (key _ _)

/-! ### Numbers of windows -/

/-- The boundary of a window meets a set. -/
def Tch (W : Finset Site) (x : Site) (Λ : Finset Site) : Prop := ∃ u ∈ Λ, u ∈ tr x W ∧ u ∉ intr (tr x W)

lemma tch_of_not {W Λ : Finset Site} {x u : Site} (hΛ : PConn (Λ : Set Site)) (hu : u ∈ Λ) (huW : u ∈ tr x W) (hn : ¬ Λ ⊆ intr (tr x W)) : Tch W x Λ := by
  by_cases h1 : Λ ⊆ tr x W
  · obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp hn
    exact ⟨v, hv, h1 hv, hv'⟩
  · obtain ⟨z, hz, hz'⟩ := meets_bdry hΛ hu huW h1
    exact ⟨z, hz, Finset.mem_sdiff.mp hz'⟩

open Classical in
lemma card_tch (W Λ : Finset Site) (A : Finset Site) : (A.filter fun x => Tch W x Λ).card ≤ Λ.card * bd (W : Set Site) := by
  have h1 : (A.filter fun x => Tch W x Λ) ⊆ Λ.biUnion fun u => (W \ intr W).image fun v => u - v := fun x hx => by
    obtain ⟨u, hu, h2, h3⟩ := (Finset.mem_filter.mp hx).2
    rw [intr_tr] at h3
    refine Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨u - x, Finset.mem_sdiff.mpr ⟨mem_tr.mp h2, fun h4 => h3 (mem_tr.mpr h4)⟩, by abel⟩⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun u _ => Finset.card_image_le.trans (card_bdry_le W)

lemma card_shift (W : Finset Site) (A : Finset Site) (u v : Site) :
    (A.filter fun x => u ∈ tr x W ∧ v ∉ tr x W).card ≤ Cl.l1 (v - u) * bd (W : Set Site) := by
  classical
  have h1 := Cl.ncr_le (M := 1) one_pos W (v - u)
  rw [one_mul] at h1
  refine le_trans ?_ h1
  unfold Cl.ncr
  have e : ∀ c : Site, c ∈ Cl.cells 1 W ↔ c ∈ W := fun c => by
    rw [Cl.mem_cells one_pos]; unfold cellSq; simp
  refine Finset.card_le_card_of_injOn (fun x => u - x) (fun x hx => ?_) fun x _ y _ hxy => sub_right_injective hxy
  obtain ⟨_, h2, h3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(e _).mpr (mem_tr.mp h2), fun h4 => h3 (mem_tr.mpr ?_)⟩)
  have h5 := (e _).mp h4
  rwa [show u - x + (v - u) = v - x by abel] at h5

open Classical in
/-- The number of the windows which contain `u` but not both sets. -/
lemma card_loss {W Λ Λ' : Finset Site} {m : ℕ} {u v : Site} (hΛ : PConn (Λ : Set Site)) (hΛ' : PConn (Λ' : Set Site)) (hu : u ∈ Λ) (hv : v ∈ Λ')
    (hum : u ∈ box m) :
    W.card ≤ ((wins W m).filter fun x => Λ ⊆ intr (tr x W) ∧ Λ' ⊆ intr (tr x W)).card + (Λ.card + Λ'.card + Cl.l1 (v - u)) * bd (W : Set Site) := by
  have h1 := card_windows (E := W) hum
  have h2 : (wins W m).filter (fun x => u ∈ tr x W) ⊆ ((wins W m).filter fun x => Λ ⊆ intr (tr x W) ∧ Λ' ⊆ intr (tr x W)) ∪
      (((wins W m).filter fun x => Tch W x Λ) ∪ (((wins W m).filter fun x => Tch W x Λ') ∪ (wins W m).filter fun x => u ∈ tr x W ∧ v ∉ tr x W)) := fun x hx => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    simp only [Finset.mem_union, Finset.mem_filter, a, true_and]
    by_cases c : v ∈ tr x W
    · by_cases d : Λ ⊆ intr (tr x W)
      · by_cases e : Λ' ⊆ intr (tr x W)
        · exact Or.inl ⟨d, e⟩
        · exact Or.inr (Or.inr (Or.inl (tch_of_not hΛ' hv c e)))
      · exact Or.inr (Or.inl (tch_of_not hΛ hu b d))
    · exact Or.inr (Or.inr (Or.inr ⟨b, c⟩))
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_union_le ((wins W m).filter fun x => Λ ⊆ intr (tr x W) ∧ Λ' ⊆ intr (tr x W))
    (((wins W m).filter fun x => Tch W x Λ) ∪ (((wins W m).filter fun x => Tch W x Λ') ∪ (wins W m).filter fun x => u ∈ tr x W ∧ v ∉ tr x W))
  have h5 := Finset.card_union_le ((wins W m).filter fun x => Tch W x Λ) (((wins W m).filter fun x => Tch W x Λ') ∪ (wins W m).filter fun x => u ∈ tr x W ∧ v ∉ tr x W)
  have h6 := Finset.card_union_le ((wins W m).filter fun x => Tch W x Λ') ((wins W m).filter fun x => u ∈ tr x W ∧ v ∉ tr x W)
  have h7 := card_tch W Λ (wins W m)
  have h8 := card_tch W Λ' (wins W m)
  have h9 := card_shift W (wins W m) u v
  rw [add_mul, add_mul]
  omega

lemma exp_bd_ge {Λ : Finset Site} (h : InC Λ) : 4 * (bd (Λ : Set Site) : ℝ) + Λ.card ≤ Real.exp (bd (Λ : Set Site)) := by
  have h1 : (4 : ℝ) ≤ bd (Λ : Set Site) := by exact_mod_cast four_le_bd Λ.finite_toSet (Finset.coe_nonempty.mpr h.1)
  have h2 : (16 : ℝ) * Λ.card ≤ (bd (Λ : Set Site) : ℝ) ^ 2 := by exact_mod_cast card_le_bd Λ
  set b : ℝ := (bd (Λ : Set Site) : ℝ)
  have h3 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ b / 2 by linarith)
  have h4 : Real.exp b = Real.exp (b / 2) * Real.exp (b / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h5 : 1 + b / 2 + b ^ 2 / 8 ≤ Real.exp (b / 2) := by linarith
  have h6 : 5 ≤ 1 + b / 2 + b ^ 2 / 8 := by nlinarith
  rw [h4]
  have h7 := mul_le_mul h5 (h6.trans h5) (by norm_num) (Real.exp_nonneg _)
  nlinarith [sq_nonneg (b - 4)]

namespace Prm

variable {P : Prm} (h : P.Ok2)

/-- Sums over the particles and over the cells. -/
lemma sum_cells {X : Finset Plane} {S : Finset Site} (hS : X.image (cellIx P.M) ⊆ S) (f : Site → Site → ℝ) :
    ∑ y ∈ X, ∑ z ∈ X, f (cellIx P.M y) (cellIx P.M z) = ∑ c ∈ S, ∑ c' ∈ S, (Mu.nc P.M X c : ℝ) * Mu.nc P.M X c' * f c c' := by
  classical
  have key : ∀ f : Site → ℝ, ∑ c ∈ S, (Mu.nc P.M X c : ℝ) * f c = ∑ x ∈ X, f (cellIx P.M x) := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := cellIx P.M) fun x hx => hS (Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl fun x hx => show f (cellIx P.M x) = f c by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]; rfl
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [key fun c => ∑ c' ∈ S, (Mu.nc P.M X c' : ℝ) * f c c']
  exact Finset.sum_congr rfl fun y _ => (key (f (cellIx P.M y))).symm

/-- The islands inside of a set. -/
noncomputable def ins (P : Prm) (O : Finset Site) (G : Finset Site) : Finset (Finset Site) :=
  @Finset.filter _ (fun Λ => Λ ⊆ intr G) (Classical.decPred _) (isC P.M P.K O)

lemma mem_ins {O G Λ : Finset Site} : Λ ∈ P.ins O G ↔ Λ ∈ isC P.M P.K O ∧ Λ ⊆ intr G := @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- The islands which are touched by a window. -/
noncomputable def tchd (P : Prm) (O : Finset Site) (W : Finset Site) (x : Site) : Finset (Finset Site) :=
  @Finset.filter _ (Tch W x) (Classical.decPred _) (isC P.M P.K O)

lemma mem_tchd {O W Λ : Finset Site} {x : Site} : Λ ∈ P.tchd O W x ↔ Λ ∈ isC P.M P.K O ∧ Tch W x Λ := @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- The particles in the islands inside of a set. -/
noncomputable def Xin (P : Prm) (X : Finset Plane) (G : Finset Site) : Finset Plane := res ((P.ins (X.image (cellIx P.M)) G).biUnion id) X

/-- The penalty for a touched island. -/
noncomputable def pen (Λ : Finset Site) : ℝ := 4 * (bd (Λ : Set Site) : ℝ) + Λ.card

lemma pen_nonneg (Λ : Finset Site) : 0 ≤ pen Λ := by unfold pen; positivity

/-- `log ω(X)`. -/
noncomputable def lw (P : Prm) (X : Finset Plane) : ℝ := P.β * (P.μ * X.card - EF 12 P.n X)

include h in
theorem window_loss (W : Finset Site) (m : ℕ) {X : Finset Plane} (hX : ∀ Λ ∈ isC P.M P.K (X.image (cellIx P.M)), Λ ⊆ box m) :
    W.card * P.lw X - bd (W : Set Site) * P.Ls (box m) X ≤
      ∑ x ∈ wins W m, (P.lw (P.Xin X (tr x W)) - ∑ Λ ∈ P.tchd (X.image (cellIx P.M)) W x, pen Λ) := by
  classical
  have h0 := h.toOk
  set O := X.image (cellIx P.M) with hO
  set b : ℝ := (bd (W : Set Site) : ℝ) with hb
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hisl : ∀ y ∈ X, ∃ Λ ∈ isC P.M P.K O, sqIx y ∈ Λ := fun y hy => exists_island h0.M0 hy
  choose! Lam hLam hsq using hisl
  have hbox : ∀ y ∈ X, sqIx y ∈ box m := fun y hy => hX _ (hLam y hy) (hsq y hy)
  have hS : O ⊆ Cl.cells P.M (box m) := fun c hc => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    rw [Cl.mem_cells h0.M0, Cl.cellSq_cellIx h0.M0]; exact hbox y hy
  -- the particles inside
  have hin : ∀ x y, y ∈ P.Xin X (tr x W) ↔ y ∈ X ∧ Lam y ⊆ intr (tr x W) := fun x y => by
    unfold Xin
    rw [mem_res, Finset.mem_biUnion]
    constructor
    · rintro ⟨hy, Λ, hΛ, hyΛ⟩
      obtain ⟨a, b⟩ := mem_ins.mp hΛ
      refine ⟨hy, ?_⟩
      rw [(isl_spec _).eq_of_mem (hLam y hy) a (hsq y hy) hyΛ]; exact b
    · rintro ⟨hy, hs⟩
      exact ⟨hy, Lam y, mem_ins.mpr ⟨hLam y hy, hs⟩, hsq y hy⟩
  have hfil : ∀ x, P.Xin X (tr x W) = X.filter fun y => Lam y ⊆ intr (tr x W) := fun x => by
    ext y; rw [hin, Finset.mem_filter]
  -- the numbers of windows
  set N : Plane → Plane → ℝ := fun y z => (((wins W m).filter fun x => Lam y ⊆ intr (tr x W) ∧ Lam z ⊆ intr (tr x W)).card : ℝ) with hN
  set JJ : Plane → ℝ := fun y => P.J (box m) O (sqIx y) with hJJ
  have hNle : ∀ y ∈ X, ∀ z, N y z ≤ W.card := fun y hy z => by
    have h1 := card_windows (E := W) (hbox y hy)
    rw [hN, ← h1]
    refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
    obtain ⟨a, b, _⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨a, intr_subset _ (b (hsq y hy))⟩
  have hJ1 : ∀ y ∈ X, ((Lam y).card : ℝ) ≤ JJ y ∧ 1 ≤ JJ y := fun y hy => by
    have h1 := le_J (P := P) (hLam y hy) (hX _ (hLam y hy)) (hsq y hy)
    have h2 := exp_bd_ge (isC_inC (hLam y hy))
    have h3 : (0 : ℝ) ≤ (bd (Lam y : Set Site) : ℝ) := Nat.cast_nonneg _
    have h4 := Real.add_one_le_exp (bd (Lam y : Set Site) : ℝ)
    exact ⟨by linarith, by linarith⟩
  have hNge : ∀ y ∈ X, ∀ z ∈ X, W.card - N y z ≤ b * (JJ y + JJ z + Cl.l1 (cellIx P.M z - cellIx P.M y)) := fun y hy z hz => by
    have h1 := card_loss (W := W) (m := m) (isC_inC (hLam y hy)).2.1 (isC_inC (hLam z hz)).2.1 (hsq y hy) (hsq z hz) (hbox y hy)
    have h2 : (W.card : ℝ) ≤ N y z + ((Lam y).card + (Lam z).card + Cl.l1 (sqIx z - sqIx y)) * b := by rw [hN, hb]; dsimp only; exact_mod_cast h1
    have h3 : (Cl.l1 (sqIx z - sqIx y) : ℝ) ≤ Cl.l1 (cellIx P.M z - cellIx P.M y) := by
      have := l1_sq h0.M0 (cellIx P.M y) (cellIx P.M z)
      rw [Cl.cellSq_cellIx h0.M0, Cl.cellSq_cellIx h0.M0] at this
      exact_mod_cast this
    have h4 := mul_le_mul_of_nonneg_left (show ((Lam y).card : ℝ) + (Lam z).card + Cl.l1 (sqIx z - sqIx y) ≤ JJ y + JJ z + Cl.l1 (cellIx P.M z - cellIx P.M y) by
      linarith [(hJ1 y hy).1, (hJ1 z hz).1]) hb0
    linarith
  -- the number of particles
  have e1 : ∑ x ∈ wins W m, ((P.Xin X (tr x W)).card : ℝ) ≤ W.card * X.card := by
    have h1 : ∀ x ∈ wins W m, ((P.Xin X (tr x W)).card : ℝ) = ∑ y ∈ X, if Lam y ⊆ intr (tr x W) then (1 : ℝ) else 0 := fun x _ => by
      rw [hfil x, Finset.card_filter]; push_cast; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    refine le_trans (le_of_eq ?_) (hNle y hy y)
    rw [hN, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [and_self]
  -- the energy
  have e2 : ∑ x ∈ wins W m, EF 12 P.n (P.Xin X (tr x W)) = 1 / 2 * ∑ y ∈ X, ∑ z ∈ X, N y z * Gen.V 12 P.n ‖y - z‖ := by
    have h1 : ∀ x ∈ wins W m, EF 12 P.n (P.Xin X (tr x W)) =
        1 / 2 * ∑ y ∈ X, ∑ z ∈ X, if Lam y ⊆ intr (tr x W) ∧ Lam z ⊆ intr (tr x W) then Gen.V 12 P.n ‖y - z‖ else 0 := fun x _ => by
      unfold EF
      rw [hfil x, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h2 : Lam y ⊆ intr (tr x W)
      · rw [ite_eq_left h2, Finset.sum_filter]
        exact Finset.sum_congr rfl fun z _ => by simp only [h2, true_and]
      · rw [ite_eq_right h2]
        exact (Finset.sum_eq_zero fun z _ => ite_eq_right fun h3 => h2 h3.1).symm
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hN, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- the penalties
  have e3 : ∑ x ∈ wins W m, ∑ Λ ∈ P.tchd O W x, pen Λ ≤ b * ∑ q ∈ box m, P.J (box m) O q := by
    have h1 : ∀ q, P.J (box m) O q = ∑ Λ ∈ isC P.M P.K O, if q ∈ Λ then Real.exp (bd (Λ : Set Site)) else 0 := fun q => by
      unfold J
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Λ
      rw [Finset.mem_filter, Finset.mem_filter, mem_isAt]
      exact ⟨fun h => ⟨h.2, h.1.2.2⟩, fun h => ⟨⟨hX Λ h.1, isC_inC h.1, h.2⟩, h.1⟩⟩
    rw [Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_comm, Finset.mul_sum]
    have h2 : ∑ x ∈ wins W m, ∑ Λ ∈ P.tchd O W x, pen Λ = ∑ Λ ∈ isC P.M P.K O, ∑ x ∈ wins W m, if Tch W x Λ then pen Λ else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Λ; rw [mem_tchd, Finset.mem_filter]
    rw [h2]
    refine Finset.sum_le_sum fun Λ hΛ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h3 : ((box m).filter fun q => q ∈ Λ) = Λ := by
      ext q; rw [Finset.mem_filter]; exact ⟨And.right, fun hq => ⟨hX Λ hΛ hq, hq⟩⟩
    rw [h3]
    have h4 : (((wins W m).filter fun x => Tch W x Λ).card : ℝ) ≤ Λ.card * b := by rw [hb]; exact_mod_cast card_tch W Λ (wins W m)
    have h5 := mul_le_mul h4 (exp_bd_ge (isC_inC hΛ)) (pen_nonneg Λ) (by positivity)
    unfold pen
    linarith
  -- the loss of the energy
  have e4 : -(1 / 2 * ∑ y ∈ X, ∑ z ∈ X, (W.card - N y z) * Gen.V 12 P.n ‖y - z‖) ≤
      b * ∑ c ∈ Cl.cells P.M (box m), ∑ c' ∈ Cl.cells P.M (box m), P.aa c c' * ((1 + 1 / 2 * Mu.mc P.M X c + 1 / 2 * Mu.mc P.M X c') * P.J (box m) O (cellSq P.M c)) := by
    set v : Plane → Plane → ℝ := fun y z => attr P.n P.M (cellIx P.M y) (cellIx P.M z) with hv
    set l : Plane → Plane → ℝ := fun y z => (Cl.l1 (cellIx P.M z - cellIx P.M y) : ℝ) with hl
    have hv0 : ∀ y z, 0 ≤ v y z := fun y z => Cl.attr_nonneg _ _ _
    have h1 : -(1 / 2 * ∑ y ∈ X, ∑ z ∈ X, (W.card - N y z) * Gen.V 12 P.n ‖y - z‖) ≤ 1 / 2 * ∑ y ∈ X, ∑ z ∈ X, b * (JJ y + JJ z + l y z) * v y z := by
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (by norm_num)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun z hz => ?_
      have h2 := Cl.neg_attr_le h0.n0 h0.hn12 ((Cl.mem_cell h0.M0).mpr (rfl : cellIx P.M y = _)) ((Cl.mem_cell h0.M0).mpr (rfl : cellIx P.M z = _))
      have h3 : 0 ≤ W.card - N y z := sub_nonneg.mpr (hNle y hy z)
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      have h5 := mul_le_mul_of_nonneg_right (hNge y hy z hz) (hv0 y z)
      rw [hv] at h5 ⊢
      linarith
    refine h1.trans ?_
    have hsym : ∑ y ∈ X, ∑ z ∈ X, b * (JJ z * v y z) = ∑ y ∈ X, ∑ z ∈ X, b * (JJ y * v y z) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by rw [hv]; dsimp only; rw [Cl.attr_comm]
    have h2 : 1 / 2 * ∑ y ∈ X, ∑ z ∈ X, b * (JJ y + JJ z + l y z) * v y z = b * ∑ y ∈ X, ∑ z ∈ X, (JJ y + 1 / 2 * l y z) * v y z := by
      have e : ∀ y z, b * (JJ y + JJ z + l y z) * v y z = b * (JJ y * v y z) + b * (JJ z * v y z) + b * (l y z * v y z) := fun y z => by ring
      have e' : ∀ y z, (JJ y + 1 / 2 * l y z) * v y z = JJ y * v y z + 1 / 2 * (l y z * v y z) := fun y z => by ring
      simp only [e, e', Finset.sum_add_distrib]
      rw [hsym]
      simp only [← Finset.mul_sum]; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ hb0
    have h3 : ∑ y ∈ X, ∑ z ∈ X, (JJ y + 1 / 2 * l y z) * v y z ≤ ∑ y ∈ X, ∑ z ∈ X, (fun c c' => P.aa c c' * P.J (box m) O (cellSq P.M c)) (cellIx P.M y) (cellIx P.M z) := by
      refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z _ => ?_
      dsimp only
      rw [Cl.cellSq_cellIx h0.M0]
      have h4 : P.aa (cellIx P.M y) (cellIx P.M z) * P.J (box m) O (sqIx y) = (JJ y + JJ y * l y z) * v y z := by
        unfold aa; rw [hJJ, hl, hv]; ring
      rw [h4]
      refine mul_le_mul_of_nonneg_right ?_ (hv0 y z)
      have h5 : 0 ≤ l y z := Nat.cast_nonneg _
      nlinarith [(hJ1 y hy).2]
    refine h3.trans ?_
    rw [sum_cells hS fun c c' => P.aa c c' * P.J (box m) O (cellSq P.M c)]
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
    have h6 : (Mu.nc P.M X c : ℝ) * Mu.nc P.M X c' ≤ 1 + 1 / 2 * Mu.mc P.M X c + 1 / 2 * Mu.mc P.M X c' := by
      refine (nc_mul_le (P := P) X X c c').trans ?_
      have : (if c ∈ X.image (cellIx P.M) ∧ c' ∈ X.image (cellIx P.M) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg (aa_nonneg (P := P) c c') (J_nonneg (P := P) (box m) O (cellSq P.M c)))
    linarith
  -- the sum
  have e5 : ∑ x ∈ wins W m, P.lw (P.Xin X (tr x W)) = P.β * (P.μ * ∑ x ∈ wins W m, ((P.Xin X (tr x W)).card : ℝ) - ∑ x ∈ wins W m, EF 12 P.n (P.Xin X (tr x W))) := by
    unfold lw
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e6 : W.card * EF 12 P.n X - ∑ x ∈ wins W m, EF 12 P.n (P.Xin X (tr x W)) = 1 / 2 * ∑ y ∈ X, ∑ z ∈ X, (W.card - N y z) * Gen.V 12 P.n ‖y - z‖ := by
    rw [e2]
    unfold EF
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [Finset.sum_sub_distrib, e5]
  have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left e1 h0.hμ) h0.β0.le
  have h9 := mul_le_mul_of_nonneg_left (e6 ▸ e4) h0.β0.le
  unfold lw Ls
  rw [← hO]
  linarith

end Prm

end LJ.Low