import SunHu.EvoBounds

/-! §8.2–8.3. Locality of exits and first-order telescoping. -/
open MeasureTheory ProbabilityTheory Finset Real Set
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Evo
open Cloud
variable {E Z : Type} [DecidableEq E] [MeasurableSpace E] [MeasurableSpace Z]

def insertion (F : Cloud E → ℝ) (c a : Cloud E) (B : ℝ) :=
  ∀ (s : Finset E), s ⊆ a.pts → ∀ x ∈ a.pts, x ∉ s →
    |F (join c ⟨insert x s⟩)-F (join c ⟨s⟩)| ≤ B

omit [MeasurableSpace E] in
theorem telescope {F : Cloud E → ℝ} {c a : Cloud E} {B : ℝ}
    (h : insertion F c a B) :
    |F (join c a)-F c| ≤ a.pts.card*B := by
  suffices ∀ s : Finset E, s ⊆ a.pts → |F (join c ⟨s⟩)-F c| ≤ s.card*B from
    this a.pts (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    have g : join c ⟨∅⟩ = c := by ext x; simp [join]
    rw [g,sub_self,abs_zero,Finset.card_empty,Nat.cast_zero,zero_mul]
  | insert x s notin ih =>
    intro inc
    obtain ⟨hx,hs⟩ := Finset.insert_subset_iff.mp inc
    rw [Finset.card_insert_of_notMem notin,Nat.cast_add,Nat.cast_one]
    exact (abs_sub_le _ (F (join c ⟨s⟩)) _).trans
      ((add_le_add (h _ hs x hx notin) (ih hs)).trans (by exact le_of_eq (by ring)))

namespace Profile
variable {p : Profile E Z} {E₀ L : ℝ}

theorem exposure_meas (p : Profile E Z) (x : Cloud E) :
    Measurable (p.exposure p.u x) := by
  apply Finset.measurable_sum
  intro s _
  let c : Cloud E := ⟨x.pts \ s⟩
  let a : Cloud E := ⟨s⟩
  have m : Measurable (fun z => p.u z c a) := by
    obtain ⟨v,e⟩ := choose_labels c
    obtain ⟨w,h⟩ := choose_labels a
    rw [←e,←h]
    exact (p.mu _ _).comp (measurable_id.prodMk
      ((measurable_const (a:=v)).prodMk (measurable_const (a:=w))))
  exact (measurable_const.mul m).ennreal_ofReal

theorem exposure_finite (p : Profile E Z) (x : Cloud E) (z : Z) :
    p.exposure p.u x z ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)

def Localized (p : Profile E Z) (D : ℝ) (x y : Cloud E) :=
  ∃ s : Set Z, MeasurableSet s ∧
    (∀ z, z ∉ s → p.exposure p.u x z = p.exposure p.u y z) ∧
    (∫⁻ z in s, p.exposure p.u x z ∂p.centres) ≤ ENNReal.ofReal D ∧
    (∫⁻ z in s, p.exposure p.u y z ∂p.centres) ≤ ENNReal.ofReal D

def total (p : Profile E Z) (x : Cloud E) :=
  (∫⁻ z, p.exposure p.u x z ∂p.centres).toReal

theorem Localized.diff {D : ℝ} {x y : Cloud E} (h : p.Localized D x y) (nn : 0 ≤ D)
    (bound : ∀ w, (∫⁻ z, p.exposure p.u w z ∂p.centres) ≤ ENNReal.ofReal L) :
    |p.total x-p.total y| ≤ D := by
  obtain ⟨s,m,e,hx,hy⟩ := h
  have k (w) : (∫⁻ z in sᶜ, p.exposure p.u w z ∂p.centres) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((setLIntegral_le_lintegral _ _).trans (bound _))
  have b (w) (t : (∫⁻ z in s, p.exposure p.u w z ∂p.centres) ≤ ENNReal.ofReal D) :
      p.total w = (∫⁻ z in s, p.exposure p.u w z ∂p.centres).toReal +
        (∫⁻ z in sᶜ, p.exposure p.u w z ∂p.centres).toReal := by
    rw [total,←lintegral_add_compl _ m,ENNReal.toReal_add
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top t) (k w)]
  have a : (∫⁻ z in sᶜ, p.exposure p.u x z ∂p.centres) =
      ∫⁻ z in sᶜ, p.exposure p.u y z ∂p.centres := setLIntegral_congr_fun m.compl e
  rw [b x hx,b y hy,a,add_sub_add_right_eq_sub]
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans (ENNReal.toReal_ofReal nn).le),
    (sub_le_self _ ENNReal.toReal_nonneg).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hy).trans (ENNReal.toReal_ofReal nn).le)⟩

theorem local_support {z : Z} {c a d : Cloud E} (e : p.back z c d a ≠ 0) :
    0 < p.u z c a ∧ 0 < p.v z c d := by
  constructor
  · exact lt_of_le_of_ne (p.gu _ _ _) (fun u => e (by simp [back,old,←u]))
  · exact lt_of_le_of_ne (p.gv _ _ _) (fun u => e (by simp [back,←u]))

theorem jump_support {z : Z} {c a d : Cloud E} (e : p.out z c a d ≠ 0) :
    0 < p.u z c a ∧ 0 < p.v z c d := by
  constructor
  · exact lt_of_le_of_ne (p.gu _ _ _) (fun u => e (by simp [out,←u]))
  · exact lt_of_le_of_ne (p.gv _ _ _) (fun u => e (by simp [out,new,←u]))

end Profile
end SunHu.Evo

