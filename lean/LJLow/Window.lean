import LJLow.Weights
import LJLow.CondVar

/-!
# Restriction of a solid set to a window

Let `C ∈ 𝒮(Q)` and let `E ⊆ Q` be connected.  `inH`/`outH` are the holes of `C` which are contained
in `E` without touching `∂*E`, respectively which touch `∂*E`; `C_x` in Section 14.4 is
`E ∖ ⋃ inH`.  `tau_window` is the estimate for the numbers of spanning trees (part (iv) of the
proof of `(A_l)`), proved with the product formula and Rayleigh's principle.
-/

namespace LJ.Low

open Finset
open SimpleGraph (Reachable Adj reachable_iff_reflTransGen)

/-- A `*`-connected set which meets `E` but not `∂*E` is contained in `E`. -/
lemma subset_of_sconn {E H : Finset Site} (hH : SConn (H : Set Site)) {x : Site} (hx : x ∈ H)
    (hxE : x ∈ E) (hd : Disjoint H (rim E)) : H ⊆ E := by
  intro y hy
  have h := hH x hx y hy
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hxE
  | @tail u v _ huv ih =>
    exact mem_of_not_rim (ih huv.1) (fun h => disjoint_left.mp hd huv.1 h) huv.2.2

open Classical in
/-- The holes inside the window. -/
noncomputable def inH (E : Finset Site) (Y : Finset (Finset Site)) : Finset (Finset Site) :=
  Y.filter fun H => H ⊆ E ∧ Disjoint H (rim E)

open Classical in
/-- The holes which touch the boundary of the window. -/
noncomputable def outH (E : Finset Site) (Y : Finset (Finset Site)) : Finset (Finset Site) :=
  Y.filter fun H => ¬ Disjoint H (rim E)

lemma mem_inH {E H : Finset Site} {Y : Finset (Finset Site)} :
    H ∈ inH E Y ↔ H ∈ Y ∧ H ⊆ E ∧ Disjoint H (rim E) := by
  classical
  rw [inH, mem_filter]

lemma mem_outH {E H : Finset Site} {Y : Finset (Finset Site)} :
    H ∈ outH E Y ↔ H ∈ Y ∧ ¬ Disjoint H (rim E) := by
  classical
  rw [outH, mem_filter]

/-- The window set `C_x`. -/
lemma window_isSol {Q C E : Finset Site} (h : IsSol Q C) (hQ : PConn (Q : Set Site))
    (hne : Q.Nonempty) : IsSol E (E \ (inH E (scs (Q \ C))).biUnion id) ∧
      scs (E \ (E \ (inH E (scs (Q \ C))).biUnion id)) = inH E (scs (Q \ C)) := by
  refine isSol_remove _ ?_ (fun H hH => (mem_inH.mp hH).2.1) (fun H hH => (mem_inH.mp hH).2.2) ?_
  · exact fun H hH => h.inH hQ (h.nonempty hne) (mem_inH.mp hH).1
  · intro H hH H' hH' hne'
    have h1 := (mem_inH.mp hH).1
    have h2 := (mem_inH.mp hH').1
    exact ⟨scs_disjoint h1 h2 hne', fun x hx y hy => scs_not_star h1 h2 hne' hx hy⟩

/-- Filling holes: `log τ` increases at most by `∑ (b(H) log 4 + 𝔥 |H|)`. -/
lemma tau_fill_many {Q C : Finset Site} (h : IsSol Q C) (hQ : PConn (Q : Set Site))
    (hne : Q.Nonempty) (Y : Finset (Finset Site)) (hY : Y ⊆ scs (Q \ C)) :
    Real.log (tau (gr ((C ∪ Y.biUnion id : Finset Site) : Set Site))) ≤
      Real.log (tau (gr (C : Set Site))) +
        ∑ H ∈ Y, (Real.log 4 * bd (H : Set Site) + hst * H.card) := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert H Y hH ih =>
    have ih' := ih fun K hK => hY (mem_insert_of_mem hK)
    have hHs := hY (mem_insert_self H Y)
    have hHH := h.inH hQ (h.nonempty hne) hHs
    have hYs : ∀ K ∈ Y, K ∈ scs (Q \ C) := fun K hK => hY (mem_insert_of_mem hK)
    set A := C ∪ Y.biUnion id with hA
    have hAH : ∀ x ∈ A, x ∉ H := by
      intro x hx hxH
      rcases mem_union.mp hx with hx | hx
      · exact (mem_sdiff.mp (scs_subset hHs hxH)).2 hx
      · obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hx
        exact hH (scs_eq_of_mem hHs (hYs K hK) hxH hxK ▸ hK)
    have ho : outer (H : Set Site)ᶜ ⊆ (A : Set Site) := by
      rintro x ⟨hx, y, hy, hxy⟩
      have hy' : y ∈ H := by simpa using hy
      have hyQ := scs_subset hHs hy'
      have hxQ : x ∈ Q := h.star_mem hyQ hxy.symm
      refine mem_coe.mpr (mem_union_left _ ?_)
      by_contra hxC
      exact hx ((mem_scs.mp hHs).2.2.2 y hy' x (mem_sdiff.mpr ⟨hxQ, hxC⟩) hxy.symm)
    have h1 := tau_glue (D := (H : Set Site)ᶜ) (C₀ := A) (K := H) hHH.2.2
      (by rw [compl_compl]; exact hHH.2.1) hHH.bonds_nonempty (fun x hx => hAH x hx)
      (by rw [compl_compl]) A.finite_toSet H.finite_toSet ho
      (by rw [compl_compl]; exact fun x hx => hx.1)
    rw [bd_compl] at h1
    have e : C ∪ (insert H Y).biUnion id = A ∪ H := by
      rw [biUnion_insert, hA, union_assoc, union_comm (Y.biUnion id)]; rfl
    rw [e, coe_union, sum_insert hH]
    have h2 : (tau (gr ((A : Set Site) ∪ (H : Set Site))) : ℝ) ≤
        4 ^ bd (H : Set Site) * (tau (gr (A : Set Site)) * tau (gr (H : Set Site))) := by
      have h3 : tau (gr ((A : Set Site) ∪ (H : Set Site))) ≤
          4 ^ bd (H : Set Site) * (tau (gr (A : Set Site)) * tau (gr (H : Set Site))) :=
        h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
      exact_mod_cast h3
    have p1 := tau_gr_pos A
    have p2 := tau_gr_pos H
    have p3 : (0 : ℝ) < tau (gr ((A : Set Site) ∪ (H : Set Site))) := by
      rw [← coe_union]; exact tau_gr_pos _
    have h4 := Real.log_le_log p3 h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul p1.ne' p2.ne', Real.log_pow] at h4
    have h5 := log_tau_le_card H
    linarith

lemma SLt_down (y : Site) : SLt (y + (0, -1)) y := Or.inl (by simp)

lemma Nbr_down (y : Site) : Nbr y (y + (0, -1)) := (show IsDir (0, -1) by simp [IsDir]).nbr y

/-- The smallest site of a set belongs to its rim. -/
lemma min_mem_rim {E : Finset Site} {e : Site} (he : e ∈ E) (hmin : ∀ z ∈ E, ¬ SLt z e) :
    e ∈ rim E :=
  mem_rim.mpr ⟨he, e + (0, -1), fun h => hmin _ h (SLt_down e), (Nbr_down e).star⟩

lemma log_gA_nonneg_of_down {A : Finset Site} {y : Site} (hy : y ∈ A) (hy' : y + (0, -1) ∈ A) :
    0 ≤ Real.log (gA A y) :=
  Real.log_nonneg (one_le_gA hy hy' (SLt_down y) (Nbr_down y))

lemma gA_pos {A : Finset Site} (hA : PConn (A : Set Site)) {y z : Site} (hy : y ∈ A) (hz : z ∈ A)
    (h : SLt z y) : 0 < gA A y := by
  have h1 := le_gA_of_reachable hy h (hA y hy z hz)
  have h2 : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ⟨y, hy⟩
  exact (by positivity : 0 < 1 / (A.card : ℝ) ^ 2).trans_le h1

lemma log_gA_le (A : Finset Site) (y : Site) : Real.log (gA A y) ≤ Real.log 4 := by
  rcases (gA_nonneg A y).eq_or_lt with h | h
  · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  · exact Real.log_le_log h (gA_le_four A y)

/-- **Part (iv) of the proof of `(A_l)`**, for one window. -/
theorem tau_window {Q C E : Finset Site} (h : IsSol Q C) (hQ : PConn (Q : Set Site))
    {o : Site} (hoQ : o ∈ Q) (homin : ∀ z ∈ Q, ¬ SLt z o) (hEQ : E ⊆ Q) (hE : PConn (E : Set Site))
    {e : Site} (he : e ∈ E) (hemin : ∀ z ∈ E, ¬ SLt z e) :
    Real.log (tau (gr ((E \ (inH E (scs (Q \ C))).biUnion id : Finset Site) : Set Site))) ≤
      ∑ y ∈ (C ∩ E).erase e, Real.log (gA C y) +
        ∑ H ∈ outH E (scs (Q \ C)), (Real.log 4 * bd (H : Set Site) + (hst + Real.log 4) * H.card) := by
  classical
  have hne : Q.Nonempty := ⟨o, hoQ⟩
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set Y := scs (Q \ C) with hY
  set D := E \ (inH E Y).biUnion id with hD
  set O := (outH E Y).biUnion id with hO
  set A := C ∪ O with hA
  have hOY : outH E Y ⊆ Y := fun H hH => (mem_outH.mp hH).1
  have hOQ : ∀ y ∈ O, y ∈ Q \ C := by
    intro y hy
    obtain ⟨H, hH, hyH⟩ := mem_biUnion.mp hy
    exact scs_subset (hOY hH) hyH
  have hAQ : A ⊆ Q := union_subset h.sub fun y hy => (mem_sdiff.mp (hOQ y hy)).1
  have hCconn : PConn (C : Set Site) := h.pconn hQ
  have hoC : o ∈ C := h.rim (min_mem_rim hoQ homin)
  obtain ⟨hDsol, _⟩ := window_isSol (E := E) h hQ hne
  have hDconn : PConn (D : Set Site) := hDsol.pconn hE
  have heD : e ∈ D := hDsol.rim (min_mem_rim he hemin)
  -- the window set is contained in the filled set
  have hDA : D ⊆ A := by
    intro y hy
    obtain ⟨hyE, hyn⟩ := mem_sdiff.mp hy
    by_cases hyC : y ∈ C
    · exact mem_union_left _ hyC
    · obtain ⟨H, hH, hyH⟩ := exists_scs (mem_sdiff.mpr ⟨hEQ hyE, hyC⟩)
      refine mem_union_right _ (mem_biUnion.mpr ⟨H, mem_outH.mpr ⟨hH, fun hd => hyn ?_⟩, hyH⟩)
      exact mem_biUnion.mpr ⟨H, mem_inH.mpr ⟨hH, subset_of_sconn (mem_scs.mp hH).2.2.1 hyH hyE hd,
        hd⟩, hyH⟩
  have hCD : C ∩ E ⊆ D := by
    intro y hy
    obtain ⟨hyC, hyE⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨hyE, fun hn => ?_⟩
    obtain ⟨H, hH, hyH⟩ := mem_biUnion.mp hn
    exact (mem_sdiff.mp (scs_subset (mem_inH.mp hH).1 hyH)).2 hyC
  -- `log g_D ≤ log g_A`
  have h1 : Real.log (tau (gr (D : Set Site))) ≤ ∑ y ∈ D.erase e, Real.log (gA A y) := by
    rw [log_tau_eq ⟨e, heD⟩ hDconn, ← add_sum_erase D _ heD,
      gA_min fun z hz => hemin z (hDsol.sub hz), Real.log_zero, zero_add]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨hye, hyD⟩ := mem_erase.mp hy
    have h2 : SLt e y := by
      rcases SLt_trichotomy e y with h | h | h
      · exact h
      · exact absurd h.symm hye
      · exact absurd h (hemin y (hDsol.sub hyD))
    exact Real.log_le_log (gA_pos hDconn hyD heD h2) (gA_mono hDA y)
  -- the sites in the holes
  have h2 : ∑ y ∈ D.erase e, Real.log (gA A y) ≤
      ∑ y ∈ (C ∩ E).erase e, Real.log (gA A y) + Real.log 4 * ∑ H ∈ outH E Y, (H.card : ℝ) := by
    have hsub : (C ∩ E).erase e ⊆ D.erase e := erase_subset_erase _ hCD
    rw [← sum_sdiff hsub, add_comm]
    refine add_le_add le_rfl ?_
    have h3 : (D.erase e \ (C ∩ E).erase e).card ≤ ∑ H ∈ outH E Y, H.card := by
      refine (card_le_card fun y hy => ?_).trans card_biUnion_le
      obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
      obtain ⟨hye, hyD⟩ := mem_erase.mp hy1
      have hyC : y ∉ C := fun hyC =>
        hy2 (mem_erase.mpr ⟨hye, mem_inter.mpr ⟨hyC, hDsol.sub hyD⟩⟩)
      exact (mem_union.mp (hDA hyD)).resolve_left hyC
    calc _ ≤ ∑ y ∈ D.erase e \ (C ∩ E).erase e, Real.log 4 := sum_le_sum fun y _ => log_gA_le A y
      _ = ((D.erase e \ (C ∩ E).erase e).card : ℝ) * Real.log 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (∑ H ∈ outH E Y, H.card : ℕ) * Real.log 4 := by gcongr
      _ = _ := by push_cast; ring
  -- comparison of `A` and `C`
  have hAconn : PConn (A : Set Site) := by
    have h3 : IsSol Q A := by
      have h4 := h.unfill (Y := Y \ outH E Y) sdiff_subset
      have h5 : Q \ (Y \ outH E Y).biUnion id = A := by
        ext y
        simp only [mem_sdiff, mem_biUnion, hA, mem_union, hO, id]
        constructor
        · rintro ⟨hyQ, hyn⟩
          by_cases hyC : y ∈ C
          · exact Or.inl hyC
          · obtain ⟨H, hH, hyH⟩ := exists_scs (mem_sdiff.mpr ⟨hyQ, hyC⟩)
            refine Or.inr ⟨H, ?_, hyH⟩
            by_contra hn
            exact hyn ⟨H, ⟨hH, hn⟩, hyH⟩
        · rintro (hyC | ⟨H, hH, hyH⟩)
          · refine ⟨h.sub hyC, ?_⟩
            rintro ⟨H, ⟨hH, _⟩, hyH⟩
            exact (mem_sdiff.mp (scs_subset hH hyH)).2 hyC
          · refine ⟨(mem_sdiff.mp (scs_subset (hOY hH) hyH)).1, ?_⟩
            rintro ⟨H', ⟨hH', hn⟩, hyH'⟩
            exact hn (scs_eq_of_mem hH' (hOY hH) hyH' hyH ▸ hH)
      rw [← h5]
      exact (isSol_remove (Y \ outH E Y)
        (fun H hH => h.inH hQ (h.nonempty hne) (mem_sdiff.mp hH).1)
        (fun H hH => (h.hole_disjoint_rim (mem_sdiff.mp hH).1).1)
        (fun H hH => (h.hole_disjoint_rim (mem_sdiff.mp hH).1).2)
        fun H hH H' hH' hne' => ⟨scs_disjoint (mem_sdiff.mp hH).1 (mem_sdiff.mp hH').1 hne',
          fun x hx y hy => scs_not_star (mem_sdiff.mp hH).1 (mem_sdiff.mp hH').1 hne' hx hy⟩).1
    exact h3.pconn hQ
  have hoA : o ∈ A := mem_union_left _ hoC
  have hterm : ∀ y ∈ C, Real.log (gA C y) ≤ Real.log (gA A y) := by
    intro y hy
    rcases SLt_trichotomy o y with h | rfl | h
    · exact Real.log_le_log (gA_pos hCconn hy hoC h) (gA_mono subset_union_left y)
    · rw [gA_min fun z hz => homin z (IsSol.sub ‹_› hz), gA_min fun z hz => homin z (hAQ hz)]
    · exact absurd h (homin y (hAQ (mem_union_left _ hy)))
  have h3 : ∑ y ∈ (C ∩ E).erase e, (Real.log (gA A y) - Real.log (gA C y)) ≤
      Real.log (tau (gr (A : Set Site))) - Real.log (tau (gr (C : Set Site))) := by
    have hdis : Disjoint C O := disjoint_left.mpr fun y hy hy' => (mem_sdiff.mp (hOQ y hy')).2 hy
    rw [log_tau_eq ⟨o, hoA⟩ hAconn, log_tau_eq ⟨o, hoC⟩ hCconn, hA, sum_union hdis, ← hA,
      add_sub_right_comm, ← sum_sub_distrib]
    have h4 : 0 ≤ ∑ y ∈ O, Real.log (gA A y) := by
      refine sum_nonneg fun y hy => ?_
      refine log_gA_nonneg_of_down (mem_union_right _ hy) ?_
      obtain ⟨H, hH, hyH⟩ := mem_biUnion.mp hy
      have hst' : Star y (y + (0, -1)) := (Nbr_down y).star
      have h5 : y + (0, -1) ∈ Q := h.star_mem (hOQ y hy) hst'
      by_cases h6 : y + (0, -1) ∈ C
      · exact mem_union_left _ h6
      · exact mem_union_right _ (mem_biUnion.mpr ⟨H, hH,
          (mem_scs.mp (hOY hH)).2.2.2 y hyH _ (mem_sdiff.mpr ⟨h5, h6⟩) hst'⟩)
    have h5 : ∑ y ∈ (C ∩ E).erase e, (Real.log (gA A y) - Real.log (gA C y)) ≤
        ∑ y ∈ C, (Real.log (gA A y) - Real.log (gA C y)) :=
      sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans inter_subset_left)
        fun y hy _ => sub_nonneg.mpr (hterm y hy)
    linarith
  have h4 := tau_fill_many h hQ hne (outH E Y) hOY
  rw [sum_sub_distrib] at h3
  have h5 : ∑ H ∈ outH E Y, (Real.log 4 * bd (H : Set Site) + (hst + Real.log 4) * H.card) =
      ∑ H ∈ outH E Y, (Real.log 4 * bd (H : Set Site) + hst * H.card) +
        Real.log 4 * ∑ H ∈ outH E Y, (H.card : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun H _ => by ring
  rw [h5]
  linarith

end LJ.Low
