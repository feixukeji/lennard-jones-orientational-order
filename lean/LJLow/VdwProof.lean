import LJLow.Shapes

/-!
# Theorem 20.1: van der Waals gluing
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

lemma cI_congr {D : Set Plane} (hD : MeasurableSet D) {F G : Finset Plane → ℝ≥0∞} (h : ∀ X : Finset Plane, (X : Set Plane) ⊆ D → F X = G X) :
    cI D F = cI D G := le_antisymm (cI_mono hD fun X hX => (h X hX).le) (cI_mono hD fun X hX => (h X hX).ge)

namespace Jn

lemma other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide

section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m) {l : Fin 2 → ℝ}

include hn hm

/-- The gain at a side, if both configurations have points in each of a family of cells along this side. -/
lemma side_strip (i : Fin 2) {X Y : Finset Plane} (hX : (X : Set Plane) ⊆ Bxs l) (hY : (Y : Set Plane) ⊆ Bxs l) (s : Finset ℕ)
    {o r d ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hdρ : (2 * d + 1) ^ 2 + r ^ 2 ≤ ρ ^ 2) (far : Bool)
    (h : ∀ Z : Finset Plane, Z = X ∨ Z = Y → ∀ k ∈ s, ∃ z ∈ Z, (if far then l i - d ≤ z i else z i ≤ d) ∧
      o + k * r ≤ z (other i) ∧ z (other i) < o + (k + 1) * r) :
    cW m n X (Y.image (rf i (if far then 2 * l i + 1 else -1))) ≤ -(s.card * -Gen.V m n ρ) := by
  have hc : (if far then 2 * l i + 1 else (-1 : ℝ)) = -1 ∨ (if far then 2 * l i + 1 else (-1 : ℝ)) = 2 * l i + 1 := by
    cases far <;> simp
  have hsep := sep_rf hX hY hc
  set c := (if far then 2 * l i + 1 else (-1 : ℝ)) with hcdef
  refine side_gain hn hm s (fun k : ℕ => {z : Plane | (if far then l i - d ≤ z i else z i ≤ d) ∧ o + k * r ≤ z (other i) ∧ z (other i) < o + (k + 1) * r})
    ?_ hsep (e := rf i c) (fun k hk => h X (Or.inl rfl) k hk) (fun k hk => ?_) ?_
  · intro a _ b _ hab
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    have h1 := hz.2; have h2 := hz'.2
    rcases lt_or_gt_of_ne hab with h3 | h3
    · have h4 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h3
      have := mul_le_mul_of_nonneg_right h4 hr.le
      linarith [h1.2, h2.1]
    · have h4 : (b : ℝ) + 1 ≤ a := by exact_mod_cast h3
      have := mul_le_mul_of_nonneg_right h4 hr.le
      linarith [h1.1, h2.2]
  · obtain ⟨z, hz, h1⟩ := h Y (Or.inr rfl) k hk
    exact ⟨rf i c z, Finset.mem_image_of_mem _ hz, by rw [rf_rf]; exact h1⟩
  · intro k _ x hx hxA y hy hyA
    rw [neg_neg]
    have h1 := hsep x hx y hy
    refine V_mono (by linarith) hm h1 ?_
    have hy' := hY (mem_rf hy) i
    have hx' := hX hx i
    have hyo := hyA.2
    rw [rf_ne (other_ne i)] at hyo
    have hyi := hyA.1
    rw [rf_same] at hyi hy'
    have hxi := hxA.1
    have e1 : |(x - y) i| ≤ 2 * d + 1 := by
      rw [PiLp.sub_apply, abs_le]
      cases far
      · simp only [Bool.false_eq_true, ite_false] at hcdef hyi hxi
        rw [hcdef] at hyi hy'
        constructor <;> linarith [hx'.1, hy'.1]
      · simp only [ite_true] at hcdef hyi hxi
        rw [hcdef] at hyi hy'
        constructor <;> linarith [hx'.2, hy'.2]
    have e2 : |(x - y) (other i)| ≤ r := by
      rw [PiLp.sub_apply, abs_le]
      constructor <;> linarith [hxA.2.1, hxA.2.2, hyo.1, hyo.2]
    fin_cases i
    · exact norm_le_coord hρ e1 e2 hdρ
    · exact norm_le_coord hρ e2 e1 (by linarith)

end

end Jn

open Jn

theorem vdwGluing : VdwGluing := by
  classical
  intro n β μ hn hn12 hβ L hL Θ hΘ
  have hn2 : (2 : ℝ) < n := by linarith
  set S : Set (Finset Plane) := {X | (X : Set Plane) ⊆ Bxs L ∧ ∀ c ∈ cellIndex L, (∃ x ∈ X, x ∈ boundaryCell L c) ↔ c ∈ Θ} with hS
  have h1 : cellIntegral n β μ L Θ = ZP 12 n β μ L S := by
    unfold cellIntegral ZP
    rw [configInt_eq]
    refine cI_congr (measurableSet_Bxs L) fun X hX => ?_
    rw [ofReal_weight n (by linarith)]
    by_cases h : ∀ c ∈ cellIndex L, (∃ x ∈ X, x ∈ boundaryCell L c) ↔ c ∈ Θ
    · rw [ite_eq_left h, Set.indicator_of_mem (show X ∈ S from ⟨hX, h⟩)]
    · rw [ite_eq_right h, Set.indicator_of_notMem fun h' : X ∈ S => h h'.2]
  set γ := -Gen.V 12 n (√85) with hγ
  have h85 : (1 : ℝ) ≤ √85 := Real.one_le_sqrt.mpr (by norm_num)
  have hγw : gammaW n = γ / 2 := by
    unfold gammaW; rw [abs_of_nonpos (V_nonpos hn2 hn12 h85)]
  set cnt : Fin 2 → Bool → ℕ := fun i b => (Θ.filter fun c => c.1 = i ∧ c.2.1 = b).card with hcnt
  have hside : ∀ (i : Fin 2) (b : Bool), ∀ X ∈ S, ∀ Y ∈ S, cW 12 n X (Y.image (rf i (if b then 2 * L i + 1 else -1))) ≤ -(cnt i b * γ) := by
    intro i b X hX Y hY
    set s : Finset ℕ := (Θ.filter fun c => c.1 = i ∧ c.2.1 = b).image fun c => c.2.2 with hs
    have hcard : s.card = cnt i b := Finset.card_image_of_injOn fun c hc c' hc' h => by
      have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc')).2
      exact Prod.ext (e1.1.trans e2.1.symm) (Prod.ext (e1.2.trans e2.2.symm) h)
    have hL3 : 1 ≤ L (other i) / 3 := by rw [le_div_iff₀ (by norm_num)]; linarith [hL (other i)]
    have hm1 : 1 ≤ numCells L i := Nat.le_floor (by exact_mod_cast hL3)
    have hm2 : L (other i) / 3 < numCells L i + 1 := Nat.lt_floor_add_one _
    have hm3 : (1 : ℝ) ≤ numCells L i := by exact_mod_cast hm1
    have hr0 : 0 < L (other i) / numCells L i := div_pos (by linarith [hL (other i)]) (by linarith)
    have hr6 : L (other i) / numCells L i ≤ 6 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [← hcard]
    refine side_strip hn2 hn12 i hX.1 hY.1 s (o := 0) (d := 3) hr0 (Real.sqrt_nonneg _) ?_ b ?_
    · rw [Real.sq_sqrt (by norm_num)]; nlinarith
    · intro Z hZ k hk
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hcΘ, rfl, rfl⟩ := Finset.mem_filter.mp hc
      have h2 : Z ∈ S := by rcases hZ with rfl | rfl <;> assumption
      obtain ⟨z, hz, h3⟩ := (h2.2 c (hΘ hcΘ)).mpr hcΘ
      refine ⟨z, hz, h3.2.1, ?_⟩
      rw [zero_add, zero_add]
      exact h3.2.2
  have hP : Pc 12 n L S (fun i => cnt i false * γ) (fun i => cnt i true * γ) :=
    ⟨fun i => by linarith [hL i], fun X hX => hX.1, fun i X hX Y hY => by simpa using hside i false X hX Y hY,
      fun i X hX Y hY => by simpa using hside i true X hX Y hY⟩
  rw [h1]
  refine (hP.bound hn2 hn12 hβ μ).trans (le_of_eq ?_)
  have hsum : (Θ.card : ℝ) = cnt 0 false + cnt 1 false + cnt 0 true + cnt 1 true := by
    have h2 := Finset.card_eq_sum_card_fiberwise (s := Θ) (t := (Finset.univ : Finset (Fin 2 × Bool))) (f := fun c => (c.1, c.2.1))
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h2
    simp only [Fintype.sum_bool, Prod.mk.injEq] at h2
    rw [h2]; push_cast; ring
  rw [hγw, hsum]
  congr 2
  ring

end LJ.Low