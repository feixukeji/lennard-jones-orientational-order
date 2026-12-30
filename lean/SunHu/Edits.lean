import SunHu.Tiling

/-! §9.1. Stability of the actual six-spoke mark under arbitrary
point edits. No bound on the density of the original gas is used. -/
open LJ LJ.Local Finset
open scoped Classical
noncomputable section
namespace SunHu

/-- Positions at which either status can differ, including newly inserted
centres. Repetitions in a list of edits can only increase its length. -/
def Edits (l : ℝ) (s : ℕ) (X Y : Config) (F : Finset Plane) :=
  ∀ x : Plane, ‖x‖ ≤ 2*(s:ℝ)+1.3*l → x ∉ F → (x ∈ X.1 ↔ x ∈ Y.1)

def unaffected (l : ℝ) (F : Finset Plane) (x : Plane) :=
  ∀ p ∈ F, 1.3*l < dist x p

theorem same_stars {l : ℝ} {s : ℕ} {X Y : Config} {F : Finset Plane}
    (h : Edits l s X Y F) {x : Plane} (hx : x ∈ (tile s).carrier) (u : unaffected l F x) :
    (ringWindow l).points (X.shift (-x)) = (ringWindow l).points (Y.shift (-x)) := by
  ext v
  rw [Window.mem_points,Window.mem_points]
  have i (S : Config) : v ∈ (S.shift (-x)).1 ↔ v+x ∈ S.1 := by
    simpa using S.mem_shift (z:=-x) (x:=v+x)
  rw [i,i]
  by_cases e : v ∈ (ringWindow l).carrier
  · have hv : ‖v‖ ≤ 1.3*l := mem_closedBall_zero_iff.mp ((ringWindow l).bounded e)
    have xx : ‖x‖ ≤ 2*(s:ℝ) := mem_closedBall_zero_iff.mp ((tile s).bounded hx)
    have notin : v+x ∉ F := by
      intro a
      have b := u _ a
      rw [dist_comm,dist_eq_norm,add_sub_cancel_right] at b
      exact (not_lt_of_ge hv) b
    rw [h _ ((norm_add_le _ _).trans (by linarith)) notin]
  · simp [e]

/-- In a cluster of diameter 1.3ℓ, a single good star limits
the size of the whole cluster to seven. -/
theorem good_seven {X : Config} {l q : ℝ} (s : Finset Plane)
    (act : ∀ x ∈ s, x ∈ X.1 ∧ good l q (X.shift (-x)))
    (diam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 1.3*l) :
    s.card ≤ 7 := by
  rcases s.eq_empty_or_nonempty with e | ⟨x,hx⟩
  · simp [e]
  have hreg := (act x hx).2
  let B := (ringWindow l).points (X.shift (-x))
  have size : B.card = 6 := by exact_mod_cast hreg.1
  have f : (s.erase x).card ≤ B.card := by
    refine card_le_card_of_injOn (· + -x) ?_ (add_left_injective _).injOn
    intro y hy
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    rw [Finset.mem_coe,Window.mem_points,Config.mem_shift]
    refine ⟨(act _ mem).1,?_⟩
    change y + -x ∈ Metric.closedBall (0:Plane) (1.3*l) \ {0}
    rw [← sub_eq_add_neg]
    exact ⟨mem_closedBall_zero_iff.mpr (by rw [←dist_eq_norm]; exact diam _ mem _ hx),
           sub_ne_zero.mpr ne⟩
  rw [card_erase_of_mem hx,size] at f
  omega

def touched (l q : ℝ) (s : ℕ) (X : Config) (F : Finset Plane) :=
  ((tile s).points X).filter fun x => ¬unaffected l F x ∧ good l q (X.shift (-x))

theorem good_packing :
    ∃ K : ℕ, ∀ (X : Config) (l q : ℝ), 0 < l → ∀ (s : ℕ) (F : Finset Plane),
      (touched l q s X F).card ≤ K * F.card := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) 1).elim_finite_subcover
    (fun x => Metric.ball x (1/2 : ℝ)) (fun _ => Metric.isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨7*B.card,?_⟩
  intro X l q hl s F
  let T := touched l q s X F
  let r := 1.3*l
  have pr : 0 < r := by unfold r; positivity
  let part (p : Plane) (z : Plane) :=
    T.filter (fun x => r⁻¹ • (x-p) ∈ Metric.ball z (1/2:ℝ))
  have bound (p z) : (part p z).card ≤ 7 := by
    apply good_seven (X:=X) (l:=l) (q:=q)
    · intro x hx
      have h := mem_filter.mp (mem_filter.mp hx).1
      exact ⟨((Window.mem_points _ _ _).mp h.1).1,h.2.2⟩
    · intro x hx y hy
      have h := dist_triangle_right (r⁻¹ • (x-p)) (r⁻¹ • (y-p)) z
      have e : dist (r⁻¹ • (x-p)) (r⁻¹ • (y-p)) < 1 := by
        linarith [Metric.mem_ball.mp (mem_filter.mp hx).2,Metric.mem_ball.mp (mem_filter.mp hy).2]
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr),dist_sub_right,
        inv_mul_lt_iff₀ pr,mul_one] at e
      exact e.le
  have inc : T ⊆ F.biUnion (fun p => B.biUnion (part p)) := by
    intro x hx
    have bad := (mem_filter.mp hx).2.1
    unfold unaffected at bad
    push Not at bad
    obtain ⟨p,hp,le⟩ := bad
    have hh : r⁻¹ • (x-p) ∈ Metric.closedBall (0:Plane) 1 := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr),
        inv_mul_le_iff₀ pr,mul_one,←dist_eq_norm]
      exact le
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hB hh)
    obtain ⟨hz,he⟩ := Set.mem_iUnion.mp hz
    exact mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hx,he⟩⟩⟩
  have up (p) : (B.biUnion (part p)).card ≤ B.card*7 := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=B) (fun z _ => bound p z)
  apply (card_le_card inc).trans
  apply card_biUnion_le.trans
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using sum_le_sum (s:=F) (fun p _ => up p)


theorem active_good {l q : ℝ} {X : Config} {x : Plane} (a : b l q X x ≠ 0) :
    good l q (X.shift (-x)) := by
  by_contra e
  exact a (ite_eq_right e)

theorem seven {X : Config} {l q : ℝ} (s : Finset Plane)
    (act : ∀ x ∈ s, x ∈ X.1 ∧ b l q X x ≠ 0)
    (diam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 1.3*l) :
    s.card ≤ 7 := good_seven (X:=X) (q:=q) s
      (fun x e => ⟨(act x e).1,active_good (act x e).2⟩) diam

def affected (l q : ℝ) (s : ℕ) (X : Config) (F : Finset Plane) :=
  ((tile s).points X).filter fun x => ¬unaffected l F x ∧ b l q X x ≠ 0

theorem packing :
    ∃ K : ℕ, ∀ (X : Config) (l q : ℝ), 0 < l → ∀ (s : ℕ) (F : Finset Plane),
      (affected l q s X F).card ≤ K * F.card := by
  obtain ⟨K,t⟩ := good_packing
  refine ⟨K,?_⟩
  intro X l q hl s F
  apply le_trans _ (t X l q hl s F)
  apply card_le_card
  intro x hx
  obtain ⟨a,b,c⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,b,active_good c⟩

private def kept (l : ℝ) (s : ℕ) (X : Config) (F : Finset Plane) :=
  ((tile s).points X).filter (unaffected l F)

private theorem mark_split (l q : ℝ) (s : ℕ) (X : Config) (F : Finset Plane) :
    G l q s X = (∑ x ∈ kept l s X F, b l q X x) +
                 ∑ x ∈ affected l q s X F, b l q X x := by
  have a := sum_filter_add_sum_filter_not ((tile s).points X) (unaffected l F) (b l q X)
  unfold G kept affected
  rw [←a]
  congr 1
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    have b := mem_filter.mp hx
    exact mem_filter.mpr ⟨b.1,b.2.1⟩
  · intro x hx hn
    by_contra b
    exact hn (mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2,b⟩)

theorem count_edits {X Y : Config} {l : ℝ} {s : ℕ} {F : Finset Plane}
    (hl : 0 < l) (a : Edits l s X Y F) : Count s X ≤ Count s Y + F.card := by
  have sub : (tile s).points X ⊆ (tile s).points Y ∪ F := by
    intro x hx
    obtain ⟨xS,h⟩ := (Window.mem_points _ _ _).mp hx
    by_cases e : x ∈ F
    · exact mem_union.mpr (.inr e)
    have b : ‖x‖ ≤ 2*(s:ℝ) := mem_closedBall_zero_iff.mp ((tile s).bounded h)
    exact mem_union.mpr (.inl ((Window.mem_points _ _ _).mpr
      ⟨(a _ (by linarith) e).mp xS,h⟩))
  unfold Count
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

/-- The extensive loss of the old configuration is at most the
new loss plus a universal cost per edit, even when particles crowd. -/
theorem transfer_edits :
    ∃ K : ℝ, 0 < K ∧ ∀ (l q : ℝ), 0 < l → ∀ (s : ℕ) (X Y : Config) (F : Finset Plane),
      Edits l s X Y F → defect l q s X ≤ defect l q s Y + K*F.card := by
  obtain ⟨k,hk⟩ := packing
  refine ⟨1+2*k,by positivity,?_⟩
  intro l q hl s X Y F a
  have eq : kept l s X F = kept l s Y F := by
    ext x
    simp only [kept,mem_filter,Window.mem_points]
    by_cases e : x ∈ (tile s).carrier ∧ unaffected l F x
    · have b : ‖x‖ ≤ 2*(s:ℝ) := mem_closedBall_zero_iff.mp ((tile s).bounded e.1)
      have no : x ∉ F := by
        intro h
        have d := e.2 x h
        rw [dist_self] at d
        linarith
      rw [a x (by linarith) no]
    · tauto
  have ke : ∑ x ∈ kept l s X F, b l q X x = ∑ x ∈ kept l s Y F, b l q Y x := by
    apply sum_congr eq
    intro x hx
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    unfold b
    rw [same_stars a ((Window.mem_points _ _ _).mp hx).2 ha]
  have nc (S : Config) :
      ‖∑ x ∈ affected l q s S F, b l q S x‖ ≤ (k:ℝ)*F.card := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun x _ => norm_b l q S x)).trans
    simpa using (show ((affected l q s S F).card:ℝ) ≤ k*(F.card:ℝ) by
      exact_mod_cast hk S l q hl s F)
  have md : ‖G l q s Y‖ - ‖G l q s X‖ ≤ 2*k*(F.card:ℝ) := by
    apply (norm_sub_norm_le _ _).trans
    rw [mark_split l q s Y F,mark_split l q s X F,ke,add_sub_add_left_eq_sub]
    exact (norm_sub_le _ _).trans (by linarith [nc X,nc Y])
  unfold defect
  linarith [count_edits hl a]

end SunHu

