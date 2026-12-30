import Orient.Thin.Branches

/-! Integrating a tree of arbitrary size with specified external
positions. The constant per integration depends only on the number of
external labels. -/
noncomputable section
open MeasureTheory Finset Function LJ
open scoped Classical ENNReal
namespace Orient.Thin.Cluster
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ] {p : Period}
  {B : Finset ι} {v a : ι} {f : ι → ι} {T D : Finset κ}
  {g : κ → ι} {z : κ → Plane} {b R : ℝ≥0∞}

def pruneCost (r : ℕ) := starCost r * ((r : ℝ≥0∞)+1)

omit [DecidableEq κ] [Fintype κ] in
lemma sum_budget (D : Finset κ) {r : ℕ} (hr : D.card ≤ r) {F : κ → ℝ≥0∞}
    {V C : ℝ≥0∞} (hV : b * V ≤ C) (h : ∀ i ∈ D, b * F i ≤ C) :
    b * (starCost D.card * (V + ∑ i ∈ D, F i)) ≤ pruneCost r * C := by
  rw [pruneCost,mul_assoc (starCost r),mul_left_comm,mul_add,mul_sum,mul_comm _ C,
    mul_add C, mul_one,add_comm (b*V)]
  refine mul_le_mul' (starCost_mono hr) (add_le_add ?_ hV)
  rw [mul_comm C]
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast hr) _

omit [DecidableEq κ] [Fintype κ] in
lemma marginal_sum (p : Period) (D : Finset κ) (B : Finset ι) (y : ι → Plane)
    (V : (ι → Plane) → ℝ≥0∞) (F : κ → (ι → Plane) → ℝ≥0∞)
    (c : κ → ℝ≥0∞) (s : ℝ≥0∞) (hV : Measurable V) (hF : ∀ i, Measurable (F i)) :
    lmarginal (fun _ => row p) B (fun t => s * (V t + ∑ i ∈ D, c i * F i t)) y =
      s * (lmarginal (fun _ => row p) B V y +
        ∑ i ∈ D, c i * lmarginal (fun _ => row p) B (F i) y) := by
  unfold lmarginal
  have hm (i) : Measurable (fun u => F i (updateFinset y B u)) :=
    (hF i).comp measurable_updateFinset
  have hv : Measurable (fun u => V (updateFinset y B u)) := hV.comp measurable_updateFinset
  have he : Measurable (fun u => V (updateFinset y B u) +
      ∑ i ∈ D, c i * F i (updateFinset y B u)) :=
    hv.add (measurable_fun_sum D fun i _ => (hm i).const_mul _)
  rw [lintegral_const_mul _ he,lintegral_add_left hv,
    lintegral_finsetSum D (f := fun i u => c i * F i (updateFinset y B u))
      (fun i _ => (hm i).const_mul _)]
  simp_rw [lintegral_const_mul _ (hm _)]

lemma prune (hp : 4 < p.L) (hf : Exit f B) (ha : a ∉ B)
    (hf' : ∀ j ∈ B, f j ∈ insert a B) (hg : ∀ j ∈ T, g j ∈ insert a B)
    (ht : T.Nonempty) (hr : ∀ w, Span p z T w → b*w ≤ R) (y : ι → Plane) :
    b * lmarginal (fun _ => row p) (insert a B) (branches p f B z g T) y ≤
      pruneCost (Fintype.card κ)^(B.card+1) * R := by
  induction B using Finset.strongInductionOn generalizing g T b with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hb
    · have h (u : Plane) : branches p f ∅ z g T (update y a u) = rays p z T u := by
        rw [branches,prod_empty,one_mul]
        refine prod_congr rfl fun j hj => ?_
        rw [show g j = a from mem_singleton.mp (hg j hj),update_self]
      rw [insert_empty_eq,lmarginal_singleton]
      simp only [h,card_empty,zero_add,pow_one]
      refine (mul_le_mul_right (integrate_star hp ht z) _).trans ?_
      have h1 := sum_budget T (card_le_univ T) (F := starPrice p z T)
        (V := 0) (C := R) (b := b) (by simp) (fun i hi => hr _ (star_span hi p z))
      simpa using h1
    obtain ⟨v,hv,hl⟩ := leaf hf hb
    have hne : a ≠ v := fun e => ha (e.symm ▸ hv)
    let D := T.filter fun i => g i = v
    have hd : Carry g v T D :=
      ⟨filter_subset _ _,fun i hi => by simp [D,hi]⟩
    let G := branches p f (B.erase v) z (advance f g v)
    let S := insert a (B.erase v)
    let I := fun T => lmarginal (fun _ => row p) S (G T) y
    have hstep : ∀ i ∈ T, advance f g v i ∈ S := by
      intro i hi
      have h' : advance f g v i ∈ insert a B ∧ advance f g v i ≠ v := by
        unfold advance
        split
        · exact ⟨hf' _ hv,hl _ hv⟩
        next e => exact ⟨hg i hi,e⟩
      unfold S
      rw [← erase_insert_of_ne hne]
      exact mem_erase.mpr h'.symm
    have he : Exit f (B.erase v) := fun C hc => hf C (hc.trans (erase_subset _ _))
    have hm : ∀ j ∈ B.erase v, f j ∈ S := by
      intro j hj
      unfold S
      rw [← erase_insert_of_ne hne]
      exact mem_erase.mpr ⟨hl j (mem_erase.mp hj).2,hf' j (mem_erase.mp hj).2⟩
    have hrec := fun {T : Finset κ} {b : ℝ≥0∞} => ih _ (erase_ssubset hv)
      (T := T) (g := advance f g v) (b := b) he (by simp [ha]) hm
    have h0 : b * I T ≤ pruneCost (Fintype.card κ)^B.card * R := by
      have h' := hrec hstep ht hr
      rw [card_erase_add_one hv] at h'
      exact h'
    have h1 (i) (hi : i ∈ D) : b * (starPrice p z D i * I (insert i (T \ D))) ≤
        pruneCost (Fintype.card κ)^B.card * R := by
      have hs : insert i (T \ D) ⊆ T := insert_subset (hd.1 hi) sdiff_subset
      have h' := hrec (T := insert i (T \ D))
        (fun j hj => hstep j (hs hj)) (insert_nonempty _ _) (b := b * starPrice p z D i)
        (fun w hw => by rw [mul_assoc]; exact hr _ (hd.promote hi hw))
      rw [card_erase_add_one hv,mul_assoc] at h'
      exact h'
    rw [lmarginal_erase' _ (branches_meas _ _ _ _ _ _) (mem_insert_of_mem hv),
      erase_insert_of_ne hne,pow_succ',mul_assoc (pruneCost _)]
    refine (mul_le_mul_right (lmarginal_mono (fun t => hd.reduce hp hv hl z t) y) b).trans ?_
    rw [marginal_sum p D S y (G T) (fun i => G (insert i (T \ D))) (starPrice p z D)
      (starCost D.card) (branches_meas _ _ _ _ _ _) (fun _ => branches_meas _ _ _ _ _ _)]
    exact sum_budget D (card_le_univ D) h0 h1

theorem marked_tree [Fintype ι] {r k : ℕ} (hp : 4 < p.L) (hr : 0 < r)
    (x : Args k) (o : Fin r → Op k) (a : ι) (hf : Exit f (univ.erase a)) (g : Fin r → ι) :
    (∫⁻ y, branches p f (univ.erase a) (fun i => x (o i).1) g univ y ∂productLaw p ι) ≤
      pruneCost r ^ Fintype.card ι * ENNReal.ofReal (tree (some p) x o) := by
  have h (j : ι) : j ∈ insert a (univ.erase a) := by simp
  have h1 := prune hp hf (notMem_erase _ _) (fun j _ => h _)
    (g := g) (T := univ) (fun j _ => h _) (⟨⟨0,hr⟩,mem_univ _⟩)
    (z := fun i => x (o i).1) (b := 1)
    (fun w hw => by rw [one_mul]; exact hw.tree_le hr) (0 : ι → Plane)
  rw [one_mul,insert_erase (mem_univ _),lmarginal_univ,card_erase_add_one (mem_univ _),
    card_univ,Fintype.card_fin] at h1
  exact h1

end Orient.Thin.Cluster
