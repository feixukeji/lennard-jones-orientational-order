import LJLocal.VolExact
import LJLocal.Exact

/-!
# Tools for the instances of the volume lemma

* relabelling of hexagonal points;
* (V1) for a sum of pair energies `w ≥ κ₁ (s-1)²`: the bonds of an order of location are distinct
  pairs;
* a hexagonal point has two consecutive neighbours in every open half plane `{z₁ > 0}`.
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {N : ℕ}

lemma HexAt.map {κ κ' : Type*} {τ : ℝ} {y : κ → Plane} {y' : κ' → Plane} {i : κ} {ν : Fin 6 → κ}
    (h : HexAt τ y i ν) (e : κ → κ') (he : Function.Bijective e)
    (hd : ∀ j k, y' (e j) - y' (e k) = y j - y k) : HexAt τ y' (e i) (fun k => e (ν k)) where
  ne k c := h.ne k (he.1 c)
  cover j hj hdist := by
    obtain ⟨j', rfl⟩ := he.2 j
    obtain ⟨k, hk⟩ := h.cover j' (fun c => hj (by rw [c])) (by rw [← hd]; exact hdist)
    exact ⟨k, by rw [hk]⟩
  len k := by rw [hd]; exact h.len k
  side k := by rw [hd]; exact h.side k
  ccw k := by rw [hd, hd]; exact h.ccw k

lemma Hexagonal.map {κ κ' : Type*} {τ : ℝ} {y : κ → Plane} {y' : κ' → Plane} {i : κ}
    (h : Hexagonal τ y i) (e : κ → κ') (he : Function.Bijective e)
    (hd : ∀ j k, y' (e j) - y' (e k) = y j - y k) : Hexagonal τ y' (e i) := by
  obtain ⟨ν, h⟩ := h
  exact ⟨_, h.map e he hd⟩

/-! ### (V1) -/

lemma ofReal_list_sum (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) :
    ENNReal.ofReal l.sum = (l.map ENNReal.ofReal).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : ∀ b ∈ l, 0 ≤ b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.sum_cons, List.map_cons, List.sum_cons,
      ENNReal.ofReal_add (h a (by simp)) (List.sum_nonneg h1), ih h1]

lemma Vd.pair_sum_le {B : Fin N → Lb N → Prop} {E : Lb N → Lb N → Prop} {L : OL N}
    (hL : Vd B E L) (f : Fin N → Lb N → ℝ≥0∞) (K : Fin N → Fin N → ℝ≥0∞) (J : Fin N → ℝ≥0∞)
    (hK : ∀ i j, K i j = K j i)
    (h : ∀ p A (P : Finset (Fin N)), p ∉ P → GA B E p A →
      (∀ q ∈ A, ∀ j, q.1 = some j → j ∈ P) → (A.map (f p)).sum ≤ ∑ j ∈ P, K p j + J p) :
    2 * (L.map fun e => (e.2.map (f e.1)).sum).sum ≤
      ∑ i ∈ (plc L).toFinset, ∑ j ∈ (plc L).toFinset.erase i, K i j +
        2 * ∑ i ∈ (plc L).toFinset, J i := by
  induction hL with
  | nil => simp [plc]
  | @snoc L p A hL hp hA hg ih =>
    have hpf : p ∉ (plc L).toFinset := by rwa [List.mem_toFinset]
    have hS : (plc (L ++ [(p, A)])).toFinset = insert p (plc L).toFinset := by
      rw [plc_append, List.toFinset_append]
      simp [Finset.union_comm]
    have h1 := h p A _ hpf hg fun q hq j hj => List.mem_toFinset.mpr (hA q hq j hj)
    set P := (plc L).toFinset with hP
    have h2 : ∑ i ∈ P, ∑ j ∈ (insert p P).erase i, K i j =
        ∑ j ∈ P, K p j + ∑ i ∈ P, ∑ j ∈ P.erase i, K i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : p ≠ i := fun e => hpf (e ▸ hi)
      rw [Finset.erase_insert_of_ne hne,
        Finset.sum_insert (fun h => hpf (Finset.mem_of_mem_erase h)), hK i p]
    rw [hS, List.map_append, List.sum_append, Finset.sum_insert hpf, Finset.sum_insert hpf,
      Finset.erase_insert hpf, h2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [mul_add]
    refine (add_le_add ih (mul_le_mul_right h1 _)).trans (le_of_eq ?_)
    ring

lemma sum_label_le {o : Option (Fin N)} {G : Set Plane} (g : Plane → ℝ≥0∞) (T : Finset (Lb N))
    (h : ∀ q ∈ T, q.1 = o ∧ q.2 ∈ G) : ∑ q ∈ T, g q.2 ≤ ∑' v : G, g v := by
  classical
  rw [tsum_subtype G g, ← Finset.sum_image (f := g) (g := fun q : Lb N => q.2)
    (fun q hq q' hq' e => Prod.ext ((h q hq).1.trans (h q' hq').1.symm) e)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v hv => ?_))
    (ENNReal.sum_le_tsum (f := G.indicator g) _)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
  rw [Set.indicator_of_mem (h q hq).2]

/-- (V1) from the total pair energy. -/
theorem v1_of_total (Γ : AddSubgroup Plane) (F : Set Plane) (w : Plane → ℝ)
    (hw : ∀ z, w (-z) = w z)
    (hq : ∀ z : Plane, |‖z‖ ^ 2 / aLJ ^ 2 - 1| ≤ 1 / 50 →
      kap1 * (‖z‖ ^ 2 / aLJ ^ 2 - 1) ^ 2 ≤ w z)
    (x : Fin N → Plane) {δ : ℝ} (hδ : 0 ≤ δ)
    (htot : ∑ i, ∑ j ∈ Finset.univ.erase i, ∑' γ : Γ, ENNReal.ofReal (w (x i - (x j + γ))) +
      2 * ∑ i, ∑' v : F, ENNReal.ofReal (w (x i - v)) ≤ ENNReal.ofReal (2 * δ))
    {L : OL N} (hL : Vd (fun p q => q ∈ Lab Γ F ∧ |sq (x p) (pos x q) - 1| ≤ 1 / 50)
      (fun _ _ => True) L) :
    kap1 * (L.map fun e => (e.2.map fun q => (sq (x e.1) (pos x q) - 1) ^ 2).sum).sum ≤ δ := by
  classical
  have hk : 0 < kap1 := by unfold kap1; norm_num
  set f : Fin N → Lb N → ℝ≥0∞ := fun p q => ENNReal.ofReal (w (x p - pos x q)) with hf
  set K : Fin N → Fin N → ℝ≥0∞ := fun i j => ∑' γ : Γ, ENNReal.ofReal (w (x i - (x j + γ)))
    with hKd
  set J : Fin N → ℝ≥0∞ := fun i => ∑' v : F, ENNReal.ofReal (w (x i - v)) with hJ
  have hK : ∀ i j, K i j = K j i := by
    intro i j
    simp only [hKd]
    rw [← (Equiv.neg Γ).tsum_eq fun γ : Γ => ENNReal.ofReal (w (x j - (x i + γ)))]
    refine tsum_congr fun γ => ?_
    rw [Equiv.neg_apply, ← hw]
    congr 2
    push_cast; abel
  have key : ∀ p A (P : Finset (Fin N)), p ∉ P →
      GA (fun p q => q ∈ Lab Γ F ∧ |sq (x p) (pos x q) - 1| ≤ 1 / 50) (fun _ _ => True) p A →
      (∀ q ∈ A, ∀ j, q.1 = some j → j ∈ P) → (A.map (f p)).sum ≤ ∑ j ∈ P, K p j + J p := by
    intro p A P _ hg hA
    rw [← List.sum_toFinset _ hg.nodup]
    have hmem : ∀ q ∈ A.toFinset, q ∈ Lab Γ F := fun q hq =>
      (hg.bond q (List.mem_toFinset.mp hq)).1
    rw [← Finset.sum_filter_add_sum_filter_not A.toFinset (fun q => q.1 ≠ none)]
    refine add_le_add ?_ ?_
    · have h1 : ∀ q ∈ A.toFinset.filter (fun q => q.1 ≠ none),
          f p q ≤ ∑ j ∈ P, if q.1 = some j then f p q else 0 := by
        intro q hq
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h2
        have h3 := hA q (List.mem_toFinset.mp h1) j hj
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun j => if q.1 = some j then f p q else 0) (fun _ _ => zero_le) h3)
        rw [if_pos hj]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_filter]
      have h2 := sum_label_le (o := some j) (G := (Γ : Set Plane))
        (fun v => ENNReal.ofReal (w (x p - (x j + v))))
        ((A.toFinset.filter fun q => q.1 ≠ none).filter fun q => q.1 = some j) (by
          intro q hq
          obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hq
          exact ⟨h4, off_mem (hmem q (Finset.mem_filter.mp h3).1) h4⟩)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_)) h2
      simp only [hf]
      rw [pos_of_some x (Finset.mem_filter.mp hq).2]
    · have h2 := sum_label_le (o := none) (G := F) (fun v => ENNReal.ofReal (w (x p - v)))
        (A.toFinset.filter fun q => ¬ q.1 ≠ none) (by
          intro q hq
          obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hq
          have h5 := not_not.mp h4
          refine ⟨h5, ?_⟩
          rcases hmem q h3 with ⟨j, h6, _⟩ | ⟨_, h6⟩
          · rw [h5] at h6; exact absurd h6 (by simp)
          · exact h6)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_)) h2
      have h5 := not_not.mp (Finset.mem_filter.mp hq).2
      change ENNReal.ofReal (w (x p - pos x q)) = ENNReal.ofReal (w (x p - q.2))
      have h6 : pos x q = q.2 := by unfold pos; rw [h5]; simp
      rw [h6]
  have h1 := hL.pair_sum_le f K J hK key
  have h2 : ∑ i ∈ (plc L).toFinset, ∑ j ∈ (plc L).toFinset.erase i, K i j +
      2 * ∑ i ∈ (plc L).toFinset, J i ≤ ENNReal.ofReal (2 * δ) := by
    refine le_trans (add_le_add ?_ (mul_le_mul_right ?_ _)) htot
    · refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset
        (Finset.erase_subset_erase i (Finset.subset_univ _))).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  set a : Fin N × List (Lb N) → ℝ := fun e =>
    (e.2.map fun q => kap1 * (sq (x e.1) (pos x q) - 1) ^ 2).sum with ha
  have ha0 : ∀ e, 0 ≤ a e := fun e => List.sum_nonneg fun b hb => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hb
    positivity
  have h3 : kap1 * (L.map fun e => (e.2.map fun q => (sq (x e.1) (pos x q) - 1) ^ 2).sum).sum =
      (L.map a).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [ha]
    rw [List.sum_map_mul_left]
  have h4 : ENNReal.ofReal (L.map a).sum ≤ (L.map fun e => (e.2.map (f e.1)).sum).sum := by
    rw [ofReal_list_sum _ fun b hb => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
      exact ha0 e, List.map_map]
    refine List.sum_le_sum fun e he => ?_
    simp only [Function.comp_apply, ha]
    rw [ofReal_list_sum _ fun b hb => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hb
      positivity, List.map_map]
    refine List.sum_le_sum fun q hq' => ?_
    exact ENNReal.ofReal_le_ofReal (hq _ ((hL.good e he).bond q hq').2)
  rw [h3]
  have h5 : ENNReal.ofReal (2 * (L.map a).sum) ≤ ENNReal.ofReal (2 * δ) := by
    rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by simp]
    exact (mul_le_mul_right h4 _).trans (h1.trans h2)
  have h6 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h5
  linarith

/-! ### Two neighbours above -/

lemma ev_eu_facts : ev (eu 2) = ev (eu 1) - ev (eu 0) ∧ ev (eu 3) = -ev (eu 0) ∧
    ev (eu 4) = -ev (eu 1) ∧ ev (eu 5) = ev (eu 0) - ev (eu 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ev_sub]; congr 1
  · rw [← ev_neg]; congr 1
  · rw [← ev_neg]; congr 1
  · rw [← ev_sub]; congr 1

/-- Second coordinates of two vectors of length `a` at angle `π/3`. -/
lemma heights (Q : Plane ≃ₗᵢ[ℝ] Plane) :
    Q (ev (eu 0)) 1 ^ 2 + Q (ev (eu 1)) 1 ^ 2 - Q (ev (eu 0)) 1 * Q (ev (eu 1)) 1 =
      3 / 4 * aLJ ^ 2 := by
  have ha : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  have hm : ∀ k, eu k ∈ OAI.SharpPlanar.firstShell := by decide
  have n0 : ‖Q (ev (eu 0))‖ ^ 2 = aLJ ^ 2 := by rw [Q.norm_map, norm_ev_unit (hm 0)]
  have n1 : ‖Q (ev (eu 1))‖ ^ 2 = aLJ ^ 2 := by rw [Q.norm_map, norm_ev_unit (hm 1)]
  have n2 : ‖Q (ev (eu 1)) - Q (ev (eu 0))‖ ^ 2 = aLJ ^ 2 := by
    rw [← map_sub, ← ev_eu_facts.1, Q.norm_map, norm_ev_unit (hm 2)]
  rw [norm_sq_coord] at n0 n1 n2
  simp only [PiLp.sub_apply] at n2
  set p := Q (ev (eu 0)) 0
  set q := Q (ev (eu 0)) 1
  set r := Q (ev (eu 1)) 0
  set s := Q (ev (eu 1)) 1
  have h1 : p * r = aLJ ^ 2 / 2 - q * s := by linarith
  have h2 : (p * r) ^ 2 = (aLJ ^ 2 - q ^ 2) * (aLJ ^ 2 - s ^ 2) := by
    rw [mul_pow, ← n0]; rw [n0, ← n1]; ring_nf
    have e1 : p ^ 2 = aLJ ^ 2 - q ^ 2 := by linarith
    have e2 : aLJ ^ 2 = r ^ 2 + s ^ 2 := n1.symm
    rw [e1, e2]; ring
  rw [h1] at h2
  refine mul_left_cancel₀ ha.ne' ?_
  linarith

lemma HexAt.two_up {κ : Type*} {y : κ → Plane} {i : κ} {ν : Fin 6 → κ}
    (h : HexAt (1 / 50) y i ν) : ∃ k, y i 1 < y (ν k) 1 ∧ y i 1 < y (ν (k + 1)) 1 := by
  have ha := aLJ_pos
  obtain ⟨Q, hQ⟩ := h.near_frame
  set t := 1 / 12 * aLJ with ht
  have up : ∀ k, t < Q (ev (eu k)) 1 → y i 1 < y (ν k) 1 := by
    intro k hk
    have h1 := (PiLp.norm_apply_le (y (ν k) - y i - Q (ev (eu k))) 1).trans (hQ k)
    rw [Real.norm_eq_abs, PiLp.sub_apply, PiLp.sub_apply] at h1
    linarith [(abs_le.mp h1).1]
  obtain ⟨e2, e3, e4, e5⟩ := ev_eu_facts
  have hh := heights Q
  set g0 := Q (ev (eu 0)) 1 with hg0
  set g1 := Q (ev (eu 1)) 1 with hg1
  have f2 : Q (ev (eu 2)) 1 = g1 - g0 := by rw [e2, map_sub, PiLp.sub_apply]
  have f3 : Q (ev (eu 3)) 1 = -g0 := by rw [e3, map_neg, PiLp.neg_apply]
  have f4 : Q (ev (eu 4)) 1 = -g1 := by rw [e4, map_neg, PiLp.neg_apply]
  have f5 : Q (ev (eu 5)) 1 = g0 - g1 := by rw [e5, map_sub, PiLp.sub_apply]
  by_contra hcon
  push Not at hcon
  have c : ∀ k, t < Q (ev (eu k)) 1 → Q (ev (eu (k + 1))) 1 ≤ t := by
    intro k hk
    by_contra h1
    exact absurd (up _ (not_le.mp h1)) (not_lt.mpr (hcon k (up k hk)))
  have c0 : t < g0 → g1 ≤ t := c 0
  have c1 : t < g1 → g1 - g0 ≤ t := fun h => by have := c 1 h; rwa [← f2]
  have c2 : t < g1 - g0 → -g0 ≤ t := fun h => by
    have := c 2 (by rw [f2]; exact h); rwa [← f3]
  have c3 : t < -g0 → -g1 ≤ t := fun h => by
    have := c 3 (by rw [f3]; exact h); rwa [← f4]
  have c4 : t < -g1 → g0 - g1 ≤ t := fun h => by
    have := c 4 (by rw [f4]; exact h); rwa [← f5]
  have c5 : t < g0 - g1 → g0 ≤ t := fun h => c 5 (by rw [f5]; exact h)
  have ht0 : 0 < t := by positivity
  have hb : ∀ u v : ℝ, |u| ≤ 2 * t → |v| ≤ 2 * t → u ^ 2 + v ^ 2 - u * v ≤ 12 * t ^ 2 := by
    intro u v hu hv
    have h1 := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    have h2 := sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
    have h3 : |u * v| ≤ 2 * t * (2 * t) := by
      rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) (by positivity)
    have h4 := (abs_le.mp h3).1
    nlinarith
  have hfin : |g0| ≤ 2 * t ∧ |g1| ≤ 2 * t := by
    rw [abs_le, abs_le]
    by_cases a1 : t < g0
    · have b1 := c0 a1
      have b2 : g0 - g1 ≤ t := by
        by_contra h1; exact absurd (c5 (not_le.mp h1)) (not_le.mpr a1)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    by_cases a2 : t < -g0
    · have b1 := c3 a2
      have b2 : g1 - g0 ≤ t := by
        by_contra h1; exact absurd (c2 (not_le.mp h1)) (not_le.mpr a2)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have a1' := not_lt.mp a1
    have a2' := not_lt.mp a2
    by_cases a3 : t < g1
    · have b1 := c1 a3
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    by_cases a4 : t < -g1
    · have b1 := c4 a4
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have a3' := not_lt.mp a3
    have a4' := not_lt.mp a4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h1 := hb g0 g1 hfin.1 hfin.2
  rw [hh, ht] at h1
  have : 0 < aLJ ^ 2 := by positivity
  nlinarith

end LJ.Local
