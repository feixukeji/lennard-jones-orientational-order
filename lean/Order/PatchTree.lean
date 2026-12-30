import Order.ExtendField
import Order.MatchField
import Orient.Design.Forest

/-! A child section inherits the site, label and direction from its
parent in the adjacent lift. The same labels then hold at every site
of the overlap. -/
noncomputable section
open LJ Metric Set
open scoped Classical
namespace Orient.Rigid

theorem field_child {S : Set Plane} {q u v : ℝ} {z w t : Plane} {g : Plane → Patch}
    (h₀ : 0 ≤ q) (hq : q ≤ 1/10000) (hu : 20 ≤ u) (hv : 20 ≤ v)
    (safe : Safe q S z u) (period : ∀ x, x ∈ S ↔ x+t ∈ S)
    (hd : dist (z+t) w ≤ (u+v)/6) (hg : Field q S w v g) :
    ∃ f, Field q S z u f ∧
      (∃ x ∈ S, dist x z ≤ 3*u/8 ∧ dist (x+t) w ≤ 3*v/8) ∧
      ∀ x ∈ S, dist x z ≤ u → dist (x+t) w ≤ v → (f x).label = (g (x+t)).label := by
  let G := fun x => translated t (g (x+t))
  have H : Field q S (w-t) v G := shifted_field period hg
  have d (x : Plane) : dist x (w-t) = dist (x+t) w := by
    rw [dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub]
  rw [← d] at hd
  have o : ∃ y, dist y z ≤ u/3 ∧ dist y (w-t) ≤ v/3 := by
    rcases le_total u v with h|h
    · exact ⟨z,by rw [dist_self]; linarith,by linarith⟩
    exact ⟨w-t,by rw [dist_comm]; linarith,by rw [dist_self]; linarith⟩
  obtain ⟨y,hy,hy'⟩ := o
  have a : y ∈ closedBall z (3*u) := mem_closedBall.mpr (by linarith)
  have b : y ∈ closedBall (w-t) (3*v) := mem_closedBall.mpr (by linarith)
  have val := H.valid y b
  obtain ⟨f,hf,e⟩ := field_seed h₀ hq (by linarith) safe a val
  refine ⟨f,hf,⟨(G y).site,val.1.good.1,?_,?_⟩,?_⟩
  · linarith [dist_triangle_left (G y).site z y,dist_comm y z,val.2]
  · rw [← d]
    linarith [dist_triangle_left (G y).site (w-t) y,dist_comm y (w-t),val.2]
  intro x hx hz hw
  rw [← d] at hw
  exact match_labels h₀ hq hf H a b e x
    ⟨⟨hx,mem_closedBall.mpr (by linarith)⟩,mem_closedBall.mpr (by linarith)⟩

end Orient.Rigid

namespace Orient.Concrete.Code

theorem tree_extend {V : Finset Cell} {p : Period} {α : Type} [Inhabited α]
    (P R : Cell → α → Prop) (L : Cell → α → Cell → α → Prop)
    (base : ∀ Q ∈ V, ∃ a, P Q a ∧ R Q a)
    (step : ∀ Q B, edge V p Q B → ∀ b, P B b → ∃ a, P Q a ∧ L Q a B b) :
    ∃ f : Cell → α, ∀ Q ∈ V, P Q (f Q) ∧ (Q = root V p Q → R Q (f Q)) ∧
      (Q ≠ root V p Q → L Q (f Q) (parent V p Q) (f (parent V p Q))) := by
  have build (n : ℕ) : ∃ f : Cell → α, ∀ Q ∈ V, depth V p Q < n →
      P Q (f Q) ∧ (Q = root V p Q → R Q (f Q)) ∧
        (Q ≠ root V p Q → L Q (f Q) (parent V p Q) (f (parent V p Q))) := by
    induction n with
    | zero => exact ⟨default,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨f,hf⟩ := ih
      have choice (Q) : ∃ a, (depth V p Q < n → a = f Q) ∧
          (Q ∈ V → depth V p Q < n+1 → P Q a ∧ (Q = root V p Q → R Q a) ∧
            (Q ≠ root V p Q → L Q a (parent V p Q) (f (parent V p Q)))) := by
        by_cases hn : depth V p Q < n
        · exact ⟨f Q,fun _ => rfl,fun h _ => hf Q h hn⟩
        by_cases h : Q ∈ V ∧ depth V p Q < n+1
        · by_cases eq : Q = root V p Q
          · obtain ⟨a,ha,r⟩ := base Q h.1
            exact ⟨a,fun u => (hn u).elim,fun _ _ => ⟨ha,fun _ => r,fun e => (e eq).elim⟩⟩
          obtain ⟨e,d⟩ := parent_step h.1 eq
          obtain ⟨a,ha,r⟩ := step Q _ e _ (hf _ e.2.1 (by omega)).1
          exact ⟨a,fun u => (hn u).elim,fun _ _ => ⟨ha,fun t => (eq t).elim,fun _ => r⟩⟩
        exact ⟨f Q,fun _ => rfl,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
      choose g hg using choice
      refine ⟨g,fun Q h d => ?_⟩
      obtain ⟨a,b,c⟩ := (hg Q).2 h d
      refine ⟨a,b,fun e => ?_⟩
      have k := (parent_step h e).2
      rw [(hg (parent V p Q)).1 (by omega)]
      exact c e
  obtain ⟨f,hf⟩ := build (V.sup (depth V p) + 1)
  exact ⟨f,fun Q h => hf Q h (Nat.lt_succ_of_le (Finset.le_sup (f := depth V p) h))⟩

end Orient.Concrete.Code
