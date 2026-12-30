import Orient.Evo.Events

/-! A pathwise bound, allowing arbitrarily many changes at the same location. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

def changes (S T : Set Plane) := (S \ T).ncard + (T \ S).ncard

lemma changes_step (S : Set Plane) (hs : S.Finite) (X A D : Cloud) :
    changes S (points ((X \ A) ∪ D)).val ≤ changes S (points X).val + A.card + D.card := by
  let T := (points X).val
  let Y := (points ((X \ A) ∪ D)).val
  have sub : S \ Y ⊆ (S \ T) ∪ (points A).val := by
    rintro x ⟨h,g⟩
    by_cases a : x ∈ T
    · obtain ⟨u,hu,rfl⟩ := a
      refine Or.inr ⟨u,?_,rfl⟩
      exact Classical.byContradiction fun n =>
        g ⟨u,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,n⟩),rfl⟩
    exact Or.inl ⟨h,a⟩
  have sup : Y \ S ⊆ (T \ S) ∪ (points D).val := by
    rintro _ ⟨⟨x,hx,rfl⟩,n⟩
    rcases Finset.mem_union.mp hx with h|h
    · exact Or.inl ⟨⟨x,(Finset.mem_sdiff.mp h).1,rfl⟩,n⟩
    exact Or.inr ⟨x,h,rfl⟩
  have count (B : Cloud) : (points B).val.ncard ≤ B.card :=
    (ncard_image_le (f := Prod.fst) B.finite_toSet).trans_eq (ncard_coe_finset B)
  have fin (B : Cloud) : (points B).val.Finite := B.finite_toSet.image _
  have a := ((ncard_le_ncard sub ((hs.sdiff).union (fin A))).trans (ncard_union_le _ _)).trans
    (Nat.add_le_add_left (count A) _)
  have d := ((ncard_le_ncard sup (((fin X).sdiff).union (fin D))).trans (ncard_union_le _ _)).trans
    (Nat.add_le_add_left (count D) _)
  change (S \ Y).ncard + (Y \ S).ncard ≤ (S \ T).ncard + (T \ S).ncard + A.card + D.card
  omega

variable {S : Set Plane} {r : Run} {p : Period} {j : ℕ} {f : Test}

def Vanishes (S : Set Plane) (r : Run) (p : Period) (j : ℕ) (f : Test) :=
  ∀ X, r.sectorOK j p X → ∀ n, changes S (points X).val ≤ n → f X n = 0

lemma attempt_support (hs : S.Finite)
    (sup : ∀ ν D, r.refill j p ν D ≠ 0 → ∀ x ∈ D, x.1 ∈ p.domain)
    (h : Vanishes S r p j f) : Vanishes S r p j (attempt r p j f) := by
  intro X hx n hn
  have inner (z : Plane) (A : Cloud) (g : r.labels j (X \ A)) :
      let ν : Channel := (z,X \ A,g)
      (integrate (r.a.topBit j+1) (r.polygon j p ν) fun D =>
        ENNReal.ofReal (r.refill j p ν D * r.gamma j p ν D * Real.exp (r.localH j p ν D)) *
          f ((X \ A) ∪ D) (n + A.card + D.card)) = 0 := by
    intro ν
    have e : integrate (r.a.topBit j+1) (r.polygon j p ν) (fun _ => 0) = 0 := by
      simp [integrate]
    refine le_antisymm ((integrate_mono ?_).trans e.le) bot_le
    intro D hd
    by_cases a : r.refill j p ν D = 0
    · simp [a]
    by_cases b : separated p r.a.η (ν.2.1 ∪ D) ∧ Disjoint ν.2.1 D
    · have ok : r.sectorOK j p ((X \ A) ∪ D) := by
        refine ⟨b.1,fun x hx' => ?_⟩
        rcases Finset.mem_union.mp hx' with u|u
        · exact hx.2 x (Finset.mem_sdiff.mp u).1
        · exact ⟨sup _ _ a x u,fun i hi => Nat.le_of_lt_succ (hd x u i hi)⟩
      rw [h _ ok _ ((changes_step S hs X A D).trans (by omega)),mul_zero]
    simp [Run.gamma,b]
  simp only [attempt,h X hx n hn,inner,mul_zero,tsum_zero,Finset.sum_const_zero,add_zero,
    lintegral_zero]

lemma jump_support (hs : S.Finite)
    (sup : ∀ ν D, r.refill j p ν D ≠ 0 → ∀ x ∈ D, x.1 ∈ p.domain)
    (h : Vanishes S r p j f) : Vanishes S r p j (jump r p j f) := by
  have g (m : ℕ) : Vanishes S r p j ((attempt r p j)^[m] f) := by
    induction m with
    | zero => exact h
    | succ m ih => rw [Function.iterate_succ_apply']; exact attempt_support hs sup ih
  intro X hx n hn
  simp only [jump,fun m => g m X hx n hn,mul_zero,tsum_zero]

lemma back_support (hs : S.Finite) (s : Schedule r j p) (h : Vanishes S r p j f)
    {X} (hx : Before r 0 p X) (n) (hn : changes S (points X).val ≤ n) :
    back r p j f X n = 0 := by
  induction j generalizing f with
  | zero =>
    exact install_const s.η (s.gates _ le_rfl) (s.minL _ le_rfl) hx
      (fun Y hy e => h Y hy n (by rw [e]; exact hn))
  | succ i ih =>
    rw [back_succ]
    apply ih s.restrict
    apply jump_support hs (s.refill i (Nat.lt_succ_self _))
    intro Y hy k hk
    exact install_const s.η (s.gates _ le_rfl) (s.minL _ le_rfl) (next_before s.hb hy)
      (fun Z hz e => h Z hz k (by rw [e]; exact hk))

def ValidEnd (r : Run) (j : ℕ) (p : Period) (x : Output) : Prop :=
  changes (p.central x.1) (p.central x.2.1) ≤ x.2.2.1 ∧
  (∀ a ∈ x.2.1.val, ∀ b ∈ x.2.1.val, a ≠ b → r.a.η < dist a b) ∧
  (x.2.2.2 = false → ∀ a ∈ x.2.1.val, Good (r.spacing j) (r.a.tol j) x.2.1.val a)

lemma lift_sep {η : ℝ} (hp : η < p.L) {T : Config} (h : distinct p η T) :
    ∀ a ∈ (p.lift T).val, ∀ b ∈ (p.lift T).val, a ≠ b → η < dist a b := by
  simp only [Period.lift,mem_iUnion,mem_range]
  rintro _ ⟨a,ha,u,rfl⟩ _ ⟨b,hb,v,rfl⟩ ne
  rw [dist_eq_norm,add_sub_add_comm,← p.shift_sub,add_comm]
  by_cases e : a = b
  · subst b
    have n : u-v ≠ 0 := sub_ne_zero.mpr fun e => ne (by rw [e])
    rw [sub_self,zero_add,Period.shift,LinearIsometryEquiv.norm_map]
    refine hp.trans_le (le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [norm_triPoint_sq]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_hexNat ⟨_,n⟩)
  exact (h _ ha _ hb e).trans_le (p.sep_le _ _ _)

lemma lift_good {ℓ q : ℝ} {T : Config}
    (h : ∀ x ∈ p.central T, Good ℓ q (p.lift T).val x) :
    ∀ x ∈ (p.lift T).val, Good ℓ q (p.lift T).val x := by
  let Y := (p.lift T).val
  have add (x) (hx : x ∈ Y) (v : Lattice) : p.shift v + x ∈ Y := by
    obtain ⟨a,ha,u,rfl⟩ := by
      simpa only [Y,Period.lift,mem_iUnion,mem_range] using hx
    refine mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,v+u,?_⟩⟩
    change p.shift (v+u) + a = p.shift v + (p.shift u + a)
    simp only [Period.shift,triPoint_add,map_add,add_assoc]
  intro x hx
  simp only [Period.lift,mem_iUnion,mem_range] at hx
  obtain ⟨a,ha,v,rfl⟩ := hx
  obtain ⟨aY,f,hf,b,c,d⟩ := h _ ha
  refine ⟨add a aY v,fun i => p.shift v + f i,fun i j e => hf (add_left_cancel e),
    fun i => ⟨add _ (b i).1 v,by simpa [near] using (b i).2⟩,?_,by simpa using d⟩
  intro y hy hn
  have e : y = p.shift v + (p.shift (-v) + y) := by
    rw [← add_assoc,← zero_sub v,p.shift_sub,p.shift_zero]; simp
  have w : near ℓ a (p.shift (-v) + y) := by
    rw [e] at hn
    simpa [near] using hn
  obtain ⟨i,hi⟩ := c _ (add _ hy (-v)) w
  exact ⟨i,by dsimp only; rw [hi,← e]⟩

theorem invalid_null (s : Schedule r j p) (hp : r.a.η < p.L)
    (init : InitialLaw r.a p (initial r p)) : law r j p {x | ¬ValidEnd r j p x} = 0 := by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [init.2.2.1] with z hz
  let S := p.central z.1
  let f : Test := fun X n => {x | ¬ValidEnd r j p x}.indicator (fun _ => (1:ℝ≥0∞))
    (p.lift z.1,p.lift (points X),n,decide (r.bad j p X))
  have v : Vanishes S r p j f := by
    intro X hx n hn
    have e : p.central (points X) = (points X).val := by
      apply inter_eq_left.mpr
      rintro _ ⟨x,h,rfl⟩
      exact (hx.2 x h).1
    apply indicator_of_notMem
    apply not_not.mpr
    refine ⟨?_,lift_sep hp (distinct_points hx.1),fun he => lift_good ?_⟩
    · simpa only [p.central_lift,e] using hn
    intro x h
    obtain ⟨y,hy,rfl⟩ := h.1
    exact of_not_not fun n => (of_decide_eq_false he) ⟨y,hy,Or.inr n⟩
  have eq : (points (plain z.2 p)).val = p.central z.2 := by
    ext y
    exact ⟨fun ⟨x,h,e⟩ => e ▸ ((plain_mem _ _ _).mp h).1,
      fun h => ⟨(y,∅),(plain_mem _ _ _).mpr ⟨h,rfl⟩,rfl⟩⟩
  refine back_support (p.central_finite z.1) s v (plain_before hz.2) _ ?_
  have sub : p.central z.2 ⊆ S := fun x h => ⟨hz.1 h.1,h.2⟩
  simp [changes,eq,sdiff_eq_empty.mpr sub,S]

end Orient.Evo
