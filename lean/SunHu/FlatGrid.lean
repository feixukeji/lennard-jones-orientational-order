import SunHu.Existence

/-! Periodic rigidity without a prescribed period basis. Closed
edge increments on a finite transitive translation graph are a
constant pair plus the two differences of one vertex function. -/
open LJ LJ.Local Finset
open scoped Classical
noncomputable section
namespace SunHu.Rigid

structure Net (ι : Type*) where
  A : Equiv.Perm ι
  B : Equiv.Perm ι
  x : ι → Plane
  y : ι → Plane
  commute : ∀ i, A (B i) = B (A i)
  curl : ∀ i, x i + y (A i) = y i + x (B i)
  connected : ∀ f : ι → Plane, (∀ i, f (A i) = f i) → (∀ i, f (B i) = f i) →
    ∀ i j, f i = f j

namespace Net
variable {ι : Type*} (g : Net ι)

def valid (p : Equiv.Perm ι) :=
  ∃ u : ι → Plane, ∀ i, g.x (p i) - g.x i = u (g.A i) - u i ∧
    g.y (p i) - g.y i = u (g.B i) - u i

theorem ident : g.valid (Equiv.refl ι) := ⟨fun _ => 0,by simp⟩

theorem next (p : Equiv.Perm ι) (h : g.valid p) :
    g.valid (g.A.trans p) ∧ g.valid (g.B.trans p) := by
  obtain ⟨u,h⟩ := h
  constructor
  · refine ⟨fun i => u (g.A i)+g.x i,?_⟩
    intro i
    obtain ⟨a,b⟩ := h (g.A i)
    simp only [Equiv.trans_apply,g.commute]
    constructor
    · linear_combination (norm:=abel) a
    · linear_combination (norm:=abel) b + g.curl i
  · refine ⟨fun i => u (g.B i)+g.y i,?_⟩
    intro i
    obtain ⟨a,b⟩ := h (g.B i)
    rw [g.commute] at a
    simp only [Equiv.trans_apply]
    constructor
    · linear_combination (norm:=abel) a - g.curl i
    · linear_combination (norm:=abel) b

variable [Fintype ι]
def translations := univ.filter g.valid

theorem invariant (f : ι → Plane) (T : Equiv.Perm ι)
    (a : ∀ p, g.valid p → g.valid (T.trans p)) (i : ι) :
    (∑ p ∈ g.translations, f (p (T i))) = ∑ p ∈ g.translations, f (p i) := by
  let t := fun p : Equiv.Perm ι => T.trans p
  have sub : g.translations.image t ⊆ g.translations := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,a q (mem_filter.mp hq).2⟩
  have inj : Function.Injective t := by
    intro p q e
    ext x
    obtain ⟨y,rfl⟩ := T.surjective x
    exact DFunLike.congr_fun e y
  have e := eq_of_subset_of_card_le sub (card_image_of_injective _ inj).ge
  have u := sum_image (s:=g.translations) (f:=fun p : Equiv.Perm ι => f (p i)) inj.injOn
  rw [e] at u
  exact u.symm

theorem decompose [Nonempty ι] : ∃ (a b : Plane) (u : ι → Plane),
    (∀ i, g.x i-a = u (g.A i)-u i) ∧ (∀ i, g.y i-b = u (g.B i)-u i) := by
  let S := g.translations
  have pos : 0 < (S.card:ℝ) := by
    have t : S.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,g.ident⟩⟩
    exact_mod_cast card_pos.mpr t
  let k := (S.card:ℝ)⁻¹
  let avg := fun (f : ι → Plane) (i : ι) => ∑ p ∈ S, f (p i)
  have c (f : ι → Plane) := g.connected (avg f)
    (g.invariant f g.A (fun p h => (g.next p h).1))
    (g.invariant f g.B (fun p h => (g.next p h).2))
  have t : ∀ p : Equiv.Perm ι, ∃ u : ι → Plane, p ∈ S → ∀ i,
      g.x (p i)-g.x i = u (g.A i)-u i ∧ g.y (p i)-g.y i = u (g.B i)-u i := by
    intro p
    by_cases h : p ∈ S
    · obtain ⟨v,r⟩ := (show g.valid p from (mem_filter.mp h).2)
      exact ⟨v,fun _ => r⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose u h using t
  let i₀ := Classical.arbitrary ι
  let v := fun i => -(k • (∑ p ∈ S, u p i))
  refine ⟨k • avg g.x i₀,k • avg g.y i₀,v,?_⟩
  have step (i : ι) (f : ι → Plane) (T : Equiv.Perm ι)
      (h : ∀ p ∈ S, f (p i)- f i = u p (T i)-u p i) :
      f i - k • avg f i₀ = v (T i)-v i := by
    have q := sum_congr (s₁:=S) rfl h
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,←Nat.cast_smul_eq_nsmul ℝ] at q
    change avg f i - (S.card:ℝ) • f i = _ at q
    rw [c _ i i₀] at q
    have r := congrArg (fun x => k • x) q
    rw [smul_sub,smul_sub,smul_smul,show k*(S.card:ℝ)=1 from inv_mul_cancel₀ pos.ne',
      one_smul] at r
    unfold v
    linear_combination (norm:=abel) -r
  exact ⟨fun i => step i _ _ (fun p e => (h p e i).1),
    fun i => step i _ _ (fun p e => (h p e i).2)⟩

end Net
end SunHu.Rigid

