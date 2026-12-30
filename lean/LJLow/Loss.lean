import LJLow.Gas

/-!
# Expectations in the gas

* `ExpLe D w R a`: the mean value of `R ≥ 0` for the weight `w` is at most `a`;
* `Prm.exp_J`: `∑_{Λ ∋ q} e^{b(Λ)}`, summed over the outer islands, has a small mean value, also after multiplication by
  `1 + ½ m_c + ½ m_{c'}`;
* `Prm.exp_loss`: the mean value of the loss function in the proof of the lower bound (A).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

/-- The mean value of `R` for the weight `w` is at most `a`. -/
def ExpLe (D : Set Plane) (w : Finset Plane → ℝ≥0∞) (R : Finset Plane → ℝ) (a : ℝ) : Prop :=
  cI D (fun X => w X * ENNReal.ofReal (R X)) ≤ ENNReal.ofReal a * cI D w

section
variable {D : Set Plane} {w : Finset Plane → ℝ≥0∞}

lemma MF.ofReal {R : Finset Plane → ℝ} (hR : MF R) : MF fun X => ENNReal.ofReal (R X) := MF.comp ENNReal.measurable_ofReal hR

lemma ExpLe.sum (hw : MF w) {ι : Type*} {s : Finset ι} {R : ι → Finset Plane → ℝ} {a : ι → ℝ} (hR : ∀ i ∈ s, MF (R i)) (h0 : ∀ i ∈ s, ∀ X, 0 ≤ R i X)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h : ∀ i ∈ s, ExpLe D w (R i) (a i)) : ExpLe D w (fun X => ∑ i ∈ s, R i X) (∑ i ∈ s, a i) := by
  unfold ExpLe
  have e : (fun X => w X * ENNReal.ofReal (∑ i ∈ s, R i X)) = fun X => ∑ i ∈ s, w X * ENNReal.ofReal (R i X) := by
    funext X; rw [ENNReal.ofReal_sum_of_nonneg fun i hi => h0 i hi X, Finset.mul_sum]
  rw [e, cI_finsum fun i hi => hw.mul (hR i hi).ofReal, ENNReal.ofReal_sum_of_nonneg ha, Finset.sum_mul]
  exact Finset.sum_le_sum h

lemma ExpLe.add (hw : MF w) {R R' : Finset Plane → ℝ} {a a' : ℝ} (hR : MF R) (hR' : MF R') (h0 : ∀ X, 0 ≤ R X) (h0' : ∀ X, 0 ≤ R' X)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (h : ExpLe D w R a) (h' : ExpLe D w R' a') : ExpLe D w (fun X => R X + R' X) (a + a') := by
  unfold ExpLe at *
  have e : (fun X => w X * ENNReal.ofReal (R X + R' X)) = fun X => w X * ENNReal.ofReal (R X) + w X * ENNReal.ofReal (R' X) := by
    funext X; rw [ENNReal.ofReal_add (h0 X) (h0' X), mul_add]
  rw [e, cI_add (hw.mul hR.ofReal) (hw.mul hR'.ofReal), ENNReal.ofReal_add ha ha', add_mul]
  exact add_le_add h h'

lemma ExpLe.const_mul (hw : MF w) {R : Finset Plane → ℝ} {a c : ℝ} (hR : MF R) (hc : 0 ≤ c) (h : ExpLe D w R a) : ExpLe D w (fun X => c * R X) (c * a) := by
  unfold ExpLe at *
  have e : (fun X => w X * ENNReal.ofReal (c * R X)) = fun X => ENNReal.ofReal c * (w X * ENNReal.ofReal (R X)) := by
    funext X; rw [ENNReal.ofReal_mul hc]; ring
  rw [e, cI_mul_left (hw.mul hR.ofReal), ENNReal.ofReal_mul hc, mul_assoc]
  exact mul_le_mul_right h _

lemma ExpLe.mono {R : Finset Plane → ℝ} {a a' : ℝ} (h : ExpLe D w R a) (ha : a ≤ a') : ExpLe D w R a' :=
  le_trans h (mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) _)

end

lemma MF.rsum {ι : Type*} {s : Finset ι} {R : ι → Finset Plane → ℝ} (hR : ∀ i ∈ s, MF (R i)) : MF fun X => ∑ i ∈ s, R i X := fun k =>
  Finset.measurable_fun_sum s fun i hi => hR i hi k

lemma MF.radd {R R' : Finset Plane → ℝ} (h : MF R) (h' : MF R') : MF fun X => R X + R' X := fun k => (h k).add (h' k)

lemma MF.rmul {R R' : Finset Plane → ℝ} (h : MF R) (h' : MF R') : MF fun X => R X * R' X := fun k => (h k).mul (h' k)

namespace Prm

open Classical in
/-- The sets `Λ ∈ 𝒞`, `q ∈ Λ ⊆ Q`. -/
noncomputable def isAt (Q : Finset Site) (q : Site) : Finset (Finset Site) := Q.powerset.filter fun Λ => InC Λ ∧ q ∈ Λ

lemma mem_isAt {Q Λ : Finset Site} {q : Site} : Λ ∈ isAt Q q ↔ Λ ⊆ Q ∧ InC Λ ∧ q ∈ Λ := by
  classical
  unfold isAt; rw [Finset.mem_filter, Finset.mem_powerset]

variable (P : Prm)

/-- `∑ e^{b(Λ)}` over the outer islands which contain `q` (there is at most one). -/
noncomputable def J (Q O : Finset Site) (q : Site) : ℝ := ∑ Λ ∈ isAt Q q, if Λ ∈ isC P.M P.K O then Real.exp (bd (Λ : Set Site)) else 0

/-- The exponent in (P). -/
noncomputable def t : ℝ := P.γ / 2 * P.β - 1

/-- `∑_w (1 + |w|₁) v_w`. -/
noncomputable def cA : ℝ := ∑' w : Site, (1 + (Cl.l1 w : ℝ)) * attr P.n P.M 0 w

/-- The standing assumptions, with the smallness condition for the islands. -/
structure Ok2 : Prop extends P.Ok where
  ht : 6 ≤ P.t
  hsm : eg (P.t - 1) * (1 + 2 * P.β * (P.M : ℝ) ^ 2 * (P.cA + P.A1)) ≤ 1

variable {P} (h : P.Ok2)

lemma J_nonneg (Q O : Finset Site) (q : Site) : 0 ≤ P.J Q O q := Finset.sum_nonneg fun Λ _ => by split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

lemma le_J {Q O Λ : Finset Site} {q : Site} (hΛ : Λ ∈ isC P.M P.K O) (hQ : Λ ⊆ Q) (hq : q ∈ Λ) : Real.exp (bd (Λ : Set Site)) ≤ P.J Q O q := by
  have h1 := Finset.single_le_sum (f := fun Λ => if Λ ∈ isC P.M P.K O then Real.exp (bd (Λ : Set Site)) else 0)
    (fun Λ _ => by split_ifs; exacts [(Real.exp_pos _).le, le_rfl]) (mem_isAt.mpr ⟨hQ, isC_inC hΛ, hq⟩)
  rw [ite_eq_left hΛ] at h1
  exact h1

/-- The weight of the gas in `W`. -/
noncomputable def wG (P : Prm) (𝒜 : Finset Site → Prop) (s : ℝ) (W : Finset Site) (X : Finset Plane) : ℝ≥0∞ := P.gs 𝒜 s W (X.image (cellIx P.M)) * P.g X

lemma MF.wG (𝒜 : Finset Site → Prop) (s : ℝ) (W : Finset Site) : MF (P.wG 𝒜 s W) := MF.int _

lemma ZZ_eq (𝒜 : Finset Site → Prop) (s : ℝ) (W : Finset Site) : P.ZZ 𝒜 s W = cI (region (W : Set Site)) (P.wG 𝒜 s W) := rfl

lemma dl_le (h : P.Ok2) : 0 ≤ Mu.dl P.β ∧ Mu.dl P.β ≤ 1 := by
  have hβ := h.toOk.hβ
  have h1 : P.β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : Real.exp (-P.β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : 0 ≤ P.β⁻¹ := inv_nonneg.mpr (by linarith)
  unfold Mu.dl
  exact ⟨mul_nonneg h3 (Real.exp_nonneg _), (mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one).trans (by norm_num)⟩

variable {𝒜 : Finset Site → Prop} (h𝒜 : ∀ Λ, 𝒜 Λ → P.FF Λ ≤ P.wt Λ * P.ZZ 𝒜 0 Λ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1)

include h h𝒜 hs0 hs

/-- (P) as an expectation. -/
lemma exp_isl (W Λ : Finset Site) :
    ExpLe (region (W : Set Site)) (P.wG 𝒜 s W) (fun X => if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then 1 else 0) (Real.exp (-P.t * bd (Λ : Set Site))) := by
  classical
  unfold ExpLe
  have e : (fun X => P.wG 𝒜 s W X * ENNReal.ofReal (if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then 1 else 0)) =
      fun X => (if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then P.gs 𝒜 s W (X.image (cellIx P.M)) else 0) * P.g X := by
    funext X; unfold wG; split_ifs <;> simp
  rw [e]
  by_cases hA : 𝒜 Λ
  · exact isl_prob h.toOk hs0 hs (h𝒜 Λ hA)
  · have e2 : (fun X : Finset Plane => (if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then P.gs 𝒜 s W (X.image (cellIx P.M)) else 0) * P.g X) = fun X => 0 * P.g X := by
      funext X
      split_ifs with h1
      · have : P.gs 𝒜 s W (X.image (cellIx P.M)) = 0 := by
          by_contra hc; exact hA (gs_pos_iff.mp hc Λ h1).1
        rw [this]
      · rfl
    rw [e2, cI_mul_left MF.g, zero_mul]
    exact zero_le

/-- The same with a factor `m_c`. -/
lemma exp_isl_mc (W Λ : Finset Site) (c : Site) :
    ExpLe (region (W : Set Site)) (P.wG 𝒜 s W) (fun X => Mu.mc P.M X c * if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then 1 else 0)
      (Real.exp (-P.t * bd (Λ : Set Site))) := by
  classical
  have h0 := h.toOk
  have h1 := exp_isl h h𝒜 hs0 hs W Λ
  unfold ExpLe at h1 ⊢
  set 𝒢 : Finset Site → ℝ≥0∞ := fun O => if Λ ∈ isC P.M P.K O then P.gs 𝒜 s W O else 0 with h𝒢
  have e1 : (fun X => P.wG 𝒜 s W X * ENNReal.ofReal (if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then 1 else 0)) = fun X => 𝒢 (X.image (cellIx P.M)) * P.g X := by
    funext X; unfold wG; rw [h𝒢]; dsimp only; split_ifs <;> simp
  have hw : Mu.wm P.n P.M P.β P.μ (Cl.cells P.M W) 𝒢 (fun _ => 0) = fun X => 𝒢 (X.image (cellIx P.M)) * P.g X := by
    funext X; unfold Mu.wm; simp only [zero_mul, Finset.sum_const_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]; rfl
  have e2 : (fun X => P.wG 𝒜 s W X * ENNReal.ofReal (Mu.mc P.M X c * if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then 1 else 0)) =
      fun X => ENNReal.ofReal (Mu.mc P.M X c) * (𝒢 (X.image (cellIx P.M)) * P.g X) := by
    funext X; unfold wG; rw [h𝒢]; dsimp only; split_ifs <;> simp [mul_comm]
  rw [e1] at h1
  rw [e2]
  refine le_trans ?_ h1
  by_cases hc : c ∈ Cl.cells P.M W
  · have hfin : P.Int W 𝒢 ≠ ∞ := Int_ne_top h0 fun O _ => by rw [h𝒢]; dsimp only; split_ifs; exacts [gs_ne_top _ _ _ _, ENNReal.zero_ne_top]
    unfold Int at hfin
    rw [region_eq h0] at hfin ⊢
    have h2 := (Mu.mult h0.hn h0.hn12 h0.hM h0.hβ h0.hβA h0.hμ hfin (η := fun _ => 0) fun c => ⟨le_rfl, by linarith [Mu.one_le_attrSum P.n P.M]⟩).2.1 c hc
    rw [hw] at h2
    refine h2.trans ?_
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (dl_le h).2) _).trans ?_
    rw [ENNReal.ofReal_one, one_mul]
  · refine cI_mono (measurableSet_region _) fun X hX => ?_
    have h3 : Mu.mc P.M X c = 0 := by
      refine Mu.mc_eq_zero ?_
      have : Mu.nc P.M X c = 0 := by
        unfold Mu.nc
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun x hx hxc => hc (hxc ▸ occ_sub h0 hX (Finset.mem_image_of_mem _ hx))
      omega
    rw [h3, ENNReal.ofReal_zero, zero_mul]
    exact zero_le

omit h𝒜 hs0 hs in
lemma sum_exp_isAt (Q : Finset Site) (q : Site) : ∑ Λ ∈ isAt Q q, Real.exp (-(P.t - 1) * bd (Λ : Set Site)) ≤ eg (P.t - 1) := by
  have h1 := sum_exp_inC q (isAt Q q) 4 (fun Λ hΛ => ?_) (by linarith [h.ht] : 3 ≤ P.t - 1)
  · simpa [eg] using h1
  · obtain ⟨_, a, b⟩ := mem_isAt.mp hΛ
    exact ⟨a, b, four_le_bd Λ.finite_toSet (Finset.coe_nonempty.mpr a.1)⟩

omit h h𝒜 hs0 hs in
lemma MF.J (Q : Finset Site) (q : Site) : MF fun X => P.J Q (X.image (cellIx P.M)) q := MF.occ P.M fun O => P.J Q O q

/-- The mean value of `J` is small. -/
theorem exp_J (W Q : Finset Site) (q : Site) :
    ExpLe (region (W : Set Site)) (P.wG 𝒜 s W) (fun X => P.J Q (X.image (cellIx P.M)) q) (eg (P.t - 1)) := by
  classical
  have h1 := ExpLe.sum (D := region (W : Set Site)) (MF.wG 𝒜 s W) (s := isAt Q q)
    (R := fun Λ X => Real.exp (bd (Λ : Set Site)) * if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then 1 else 0)
    (a := fun Λ => Real.exp (bd (Λ : Set Site)) * Real.exp (-P.t * bd (Λ : Set Site)))
    (fun Λ _ => (MF.const _).rmul (MF.occ P.M fun O => if Λ ∈ isC P.M P.K O then (1 : ℝ) else 0))
    (fun Λ _ X => mul_nonneg (Real.exp_nonneg _) (by split_ifs <;> norm_num)) (fun Λ _ => by positivity)
    fun Λ _ => (exp_isl h h𝒜 hs0 hs W Λ).const_mul (MF.wG 𝒜 s W) (MF.occ P.M fun O => if Λ ∈ isC P.M P.K O then (1 : ℝ) else 0) (Real.exp_nonneg _)
  refine ExpLe.mono (a := ∑ Λ ∈ isAt Q q, Real.exp (bd (Λ : Set Site)) * Real.exp (-P.t * bd (Λ : Set Site))) ?_ ?_
  · convert h1 using 2
    unfold J
    exact Finset.sum_congr rfl fun Λ _ => by split_ifs <;> simp
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun Λ _ => ?_)) (sum_exp_isAt h Q q)
    rw [← Real.exp_add]; congr 1; ring

theorem exp_J_mc (W Q : Finset Site) (q c : Site) :
    ExpLe (region (W : Set Site)) (P.wG 𝒜 s W) (fun X => Mu.mc P.M X c * P.J Q (X.image (cellIx P.M)) q) (eg (P.t - 1)) := by
  classical
  have hm : ∀ Λ : Finset Site, MF fun X => Mu.mc P.M X c * if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then (1 : ℝ) else 0 := fun Λ =>
    (Mu.MF.mc c).rmul (MF.occ P.M fun O => if Λ ∈ isC P.M P.K O then (1 : ℝ) else 0)
  have h1 := ExpLe.sum (D := region (W : Set Site)) (MF.wG 𝒜 s W) (s := isAt Q q)
    (R := fun Λ X => Real.exp (bd (Λ : Set Site)) * (Mu.mc P.M X c * if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then 1 else 0))
    (a := fun Λ => Real.exp (bd (Λ : Set Site)) * Real.exp (-P.t * bd (Λ : Set Site)))
    (fun Λ _ => (MF.const _).rmul (hm Λ))
    (fun Λ _ X => mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Mu.mc_nonneg _ _) (by split_ifs <;> norm_num))) (fun Λ _ => by positivity)
    fun Λ _ => (exp_isl_mc h h𝒜 hs0 hs W Λ c).const_mul (MF.wG 𝒜 s W) (hm Λ) (Real.exp_nonneg _)
  refine ExpLe.mono (a := ∑ Λ ∈ isAt Q q, Real.exp (bd (Λ : Set Site)) * Real.exp (-P.t * bd (Λ : Set Site))) ?_ ?_
  · convert h1 using 2
    unfold J
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Λ _ => by split_ifs <;> simp [mul_comm]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun Λ _ => ?_)) (sum_exp_isAt h Q q)
    rw [← Real.exp_add]; congr 1; ring

omit h h𝒜 hs0 hs

/-- `(1 + |w|₁) v_w` for `w = c' - c`. -/
noncomputable def aa (P : Prm) (c c' : Site) : ℝ := (1 + (Cl.l1 (c' - c) : ℝ)) * attr P.n P.M c c'

lemma aa_nonneg (c c' : Site) : 0 ≤ P.aa c c' := mul_nonneg (by positivity) (Cl.attr_nonneg _ _ _)

include h in
lemma summable_cA : Summable fun w : Site => (1 + (Cl.l1 w : ℝ)) * attr P.n P.M 0 w := by
  have hM2 : 2 ≤ P.M := by have := h.toOk.hM.1; omega
  have e : Cl.far P.n P.M 0 = attr P.n P.M 0 := by
    funext w; unfold Cl.far; rw [ite_eq_left (by rw [Nat.cast_zero]; exact Cl.cellNorm_nonneg _ _)]
  obtain ⟨s1, s2⟩ := Cl.summable_far h.toOk.hn h.toOk.hn12 hM2 0
  rw [e] at s1 s2
  exact (s1.add s2).congr fun w => by ring

lemma cA_nonneg : 0 ≤ P.cA := tsum_nonneg fun w => mul_nonneg (by positivity) (Cl.attr_nonneg _ _ _)

include h in
lemma sum_aa_le (c : Site) (S : Finset Site) : ∑ c' ∈ S, P.aa c c' ≤ P.cA := by
  have h1 := (summable_cA h).comp_injective (sub_left_injective (b := c))
  have h2 : ∑' c' : Site, (1 + (Cl.l1 (c' - c) : ℝ)) * attr P.n P.M 0 (c' - c) = P.cA :=
    (Equiv.subRight c).tsum_eq fun w : Site => (1 + (Cl.l1 w : ℝ)) * attr P.n P.M 0 w
  rw [← h2]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun c' _ => ?_)) (h1.sum_le_tsum S fun c' _ => mul_nonneg (by positivity) (Cl.attr_nonneg _ _ _))
  unfold aa
  rw [Cl.attr_eq]

/-- The loss function for a window with boundary `b` and `k` sites, without the factor `b / k`. -/
noncomputable def Ls (P : Prm) (Q : Finset Site) (X : Finset Plane) : ℝ :=
  ∑ q ∈ Q, P.J Q (X.image (cellIx P.M)) q + P.β * ∑ c ∈ Cl.cells P.M Q, ∑ c' ∈ Cl.cells P.M Q,
    P.aa c c' * ((1 + 1 / 2 * Mu.mc P.M X c + 1 / 2 * Mu.mc P.M X c') * P.J Q (X.image (cellIx P.M)) (cellSq P.M c))

lemma Lfac_nonneg (Q : Finset Site) (X : Finset Plane) (c c' : Site) :
    0 ≤ (1 + 1 / 2 * Mu.mc P.M X c + 1 / 2 * Mu.mc P.M X c') * P.J Q (X.image (cellIx P.M)) (cellSq P.M c) := by
  have := Mu.mc_nonneg (M := P.M) X c
  have := Mu.mc_nonneg (M := P.M) X c'
  exact mul_nonneg (by linarith) (J_nonneg _ _ _)

include h in
lemma Ls_nonneg (Q : Finset Site) (X : Finset Plane) : 0 ≤ P.Ls Q X :=
  add_nonneg (Finset.sum_nonneg fun q _ => J_nonneg _ _ _) (mul_nonneg h.toOk.β0.le
    (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun c' _ => mul_nonneg (aa_nonneg _ _) (Lfac_nonneg _ _ _ _)))

lemma MF.Lfac (Q : Finset Site) (c c' : Site) :
    MF fun X => (1 + 1 / 2 * Mu.mc P.M X c + 1 / 2 * Mu.mc P.M X c') * P.J Q (X.image (cellIx P.M)) (cellSq P.M c) :=
  (((MF.const _).radd ((MF.const _).rmul (Mu.MF.mc c))).radd ((MF.const _).rmul (Mu.MF.mc c'))).rmul (MF.J Q _)

lemma MF.Ls (Q : Finset Site) : MF (P.Ls Q) :=
  (MF.rsum fun q _ => MF.J Q q).radd ((MF.const _).rmul (MF.rsum fun c _ => MF.rsum fun c' _ => (MF.const _).rmul (MF.Lfac Q c c')))

include h h𝒜 hs0 hs in
/-- The mean value of the loss function. -/
theorem exp_loss (Q : Finset Site) : ExpLe (region (Q : Set Site)) (P.wG 𝒜 s Q) (P.Ls Q) Q.card := by
  classical
  have hε : 0 ≤ eg (P.t - 1) := (eg_pos _).le
  have hw := MF.wG (P := P) 𝒜 s Q
  have h1 : ∀ c c', ExpLe (region (Q : Set Site)) (P.wG 𝒜 s Q)
      (fun X => (1 + 1 / 2 * Mu.mc P.M X c + 1 / 2 * Mu.mc P.M X c') * P.J Q (X.image (cellIx P.M)) (cellSq P.M c)) (2 * eg (P.t - 1)) := by
    intro c c'
    have a1 := exp_J h h𝒜 hs0 hs Q Q (cellSq P.M c)
    have a2 : ∀ d, ExpLe (region (Q : Set Site)) (P.wG 𝒜 s Q) (fun X => 1 / 2 * (Mu.mc P.M X d * P.J Q (X.image (cellIx P.M)) (cellSq P.M c))) (1 / 2 * eg (P.t - 1)) :=
      fun d => (exp_J_mc h h𝒜 hs0 hs Q Q (cellSq P.M c) d).const_mul hw ((Mu.MF.mc d).rmul (MF.J Q _)) (by norm_num)
    have m1 : ∀ d, MF fun X => 1 / 2 * (Mu.mc P.M X d * P.J Q (X.image (cellIx P.M)) (cellSq P.M c)) := fun d =>
      (MF.const _).rmul ((Mu.MF.mc d).rmul (MF.J Q _))
    have n1 : ∀ d, ∀ X : Finset Plane, 0 ≤ 1 / 2 * (Mu.mc P.M X d * P.J Q (X.image (cellIx P.M)) (cellSq P.M c)) := fun d X =>
      mul_nonneg (by norm_num) (mul_nonneg (Mu.mc_nonneg _ _) (J_nonneg _ _ _))
    have a3 := ExpLe.add hw ((MF.J Q (cellSq P.M c)).radd (m1 c)) (m1 c') (fun X => add_nonneg (J_nonneg _ _ _) (n1 c X)) (n1 c') (by positivity) (by positivity)
      (ExpLe.add hw (MF.J Q (cellSq P.M c)) (m1 c) (fun X => J_nonneg _ _ _) (n1 c) hε (by positivity) a1 (a2 c)) (a2 c')
    refine ExpLe.mono (a := eg (P.t - 1) + 1 / 2 * eg (P.t - 1) + 1 / 2 * eg (P.t - 1)) ?_ (by linarith)
    convert a3 using 2
    ring
  have h2 : ExpLe (region (Q : Set Site)) (P.wG 𝒜 s Q) (fun X => ∑ c ∈ Cl.cells P.M Q, ∑ c' ∈ Cl.cells P.M Q,
      P.aa c c' * ((1 + 1 / 2 * Mu.mc P.M X c + 1 / 2 * Mu.mc P.M X c') * P.J Q (X.image (cellIx P.M)) (cellSq P.M c)))
      (∑ c ∈ Cl.cells P.M Q, ∑ c' ∈ Cl.cells P.M Q, P.aa c c' * (2 * eg (P.t - 1))) := by
    refine ExpLe.sum hw (fun c _ => MF.rsum fun c' _ => (MF.const _).rmul (MF.Lfac Q c c'))
      (fun c _ X => Finset.sum_nonneg fun c' _ => mul_nonneg (aa_nonneg _ _) (Lfac_nonneg _ _ _ _))
      (fun c _ => Finset.sum_nonneg fun c' _ => mul_nonneg (aa_nonneg _ _) (by positivity)) fun c _ => ?_
    exact ExpLe.sum hw (fun c' _ => (MF.const _).rmul (MF.Lfac Q c c')) (fun c' _ X => mul_nonneg (aa_nonneg _ _) (Lfac_nonneg _ _ _ _))
      (fun c' _ => mul_nonneg (aa_nonneg _ _) (by positivity)) fun c' _ => (h1 c c').const_mul hw (MF.Lfac Q c c') (aa_nonneg _ _)
  have mS := MF.rsum (s := Cl.cells P.M Q) fun c _ => MF.rsum (s := Cl.cells P.M Q) fun c' _ => (MF.const (P.aa c c')).rmul (MF.Lfac (P := P) Q c c')
  have h3 := ExpLe.sum (D := region (Q : Set Site)) hw (s := Q) (R := fun q X => P.J Q (X.image (cellIx P.M)) q) (a := fun _ => eg (P.t - 1))
    (fun q _ => MF.J Q q) (fun q _ X => J_nonneg _ _ _) (fun _ _ => hε) fun q _ => exp_J h h𝒜 hs0 hs Q Q q
  have hS0 : 0 ≤ ∑ c ∈ Cl.cells P.M Q, ∑ c' ∈ Cl.cells P.M Q, P.aa c c' * (2 * eg (P.t - 1)) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun c' _ => mul_nonneg (aa_nonneg _ _) (by positivity)
  have h4 := ExpLe.add hw (MF.rsum fun q _ => MF.J Q q) ((MF.const P.β).rmul mS) (fun X => Finset.sum_nonneg fun q _ => J_nonneg _ _ _)
    (fun X => mul_nonneg h.toOk.β0.le (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun c' _ => mul_nonneg (aa_nonneg _ _) (Lfac_nonneg _ _ _ _)))
    (Finset.sum_nonneg fun _ _ => hε) (mul_nonneg h.toOk.β0.le hS0) h3 (h2.const_mul hw mS h.toOk.β0.le)
  refine ExpLe.mono h4 ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h5 : ∑ c ∈ Cl.cells P.M Q, ∑ c' ∈ Cl.cells P.M Q, P.aa c c' * (2 * eg (P.t - 1)) ≤ (P.M : ℝ) ^ 2 * Q.card * (P.cA * (2 * eg (P.t - 1))) := by
    have h6 : ((Cl.cells P.M Q).card : ℝ) = (P.M : ℝ) ^ 2 * Q.card := by rw [Cl.card_cells h.toOk.M0]; push_cast; ring
    rw [← h6, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_aa_le h c _) (by positivity)
  have h7 := mul_le_mul_of_nonneg_left h5 h.toOk.β0.le
  have h8 := mul_le_mul_of_nonneg_left h.hsm (Nat.cast_nonneg (α := ℝ) Q.card)
  have h9 : 0 ≤ (Q.card : ℝ) * (eg (P.t - 1) * (2 * P.β * (P.M : ℝ) ^ 2 * P.A1)) := by
    have := h.toOk.β0.le
    have : 0 ≤ P.A1 := by
      unfold A1 Cl.farSum
      exact mul_nonneg (by positivity) (tsum_nonneg fun w => mul_nonneg (by positivity) (Cl.far_nonneg _ _ _ _))
    positivity
  nlinarith

end Prm

end LJ.Low