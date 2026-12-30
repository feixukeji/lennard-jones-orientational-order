import Orient.Rec.Fibre.Tables

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω : Type} [MeasurableSpace Ω]

def pinKey (p : Period) (M : ℕ) (x : Plane) :=
  toLex (toLex (Record.cellIndex p (2^Nat.clog 2 M) x),key x)

def ordinal (p : Period) (M : ℕ) (K : Finset Plane) (x : Plane) :=
  (K.filter fun y => pinKey p M y < pinKey p M x).card

lemma key_pin (p : Period) (M : ℕ) (K : Finset Plane) :
    StrictMono (pinKey p M ∘ pin p M K) := by
  have h : Function.Injective (pinKey p M) := by
    intro x y e
    exact key_injective (congrArg (fun z => (ofLex z).2) e)
  have c := Finset.card_image_of_injective K h
  let F := (K.image (pinKey p M)).orderEmbOfFin c
  have e : pinKey p M ∘ pin p M K = F := by
    funext i
    obtain ⟨u,m,t⟩ := Finset.mem_image.mp ((K.image (pinKey p M)).orderEmbOfFin_mem c i)
    have eq : pin p M K i = u := by
      unfold pin
      dsimp only
      unfold pinKey at c t
      rw [dite_eq_left c,← t]
      exact plane_ext rfl rfl
    exact (congrArg _ eq).trans t
  rw [e]
  exact F.strictMono

lemma ordinal_pin (p : Period) (M : ℕ) (K : Finset Plane) (i : Fin K.card) :
    ordinal p M K (pin p M K i) = i.val := by
  have m := key_pin p M K
  let f := pin p M K
  have e : K.filter (fun y => pinKey p M y < pinKey p M (f i)) = (Finset.Iio i).image f := by
    apply Finset.ext
    intro y
    rw [Finset.mem_filter]
    conv_lhs => lhs; rw [← show Finset.univ.image f = K from pins p M K]
    constructor
    · rintro ⟨h,t⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨j,Finset.mem_Iio.mpr (m.lt_iff_lt.mp t),rfl⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),m (Finset.mem_Iio.mp hj)⟩
  exact (congrArg Finset.card e).trans ((Finset.card_image_of_injective _
    (Function.Injective.of_comp m.injective)).trans (by simp))

lemma pinKey_lt (p : Period) (M : ℕ) {f g : Ω → Plane} (a : Measurable f) (b : Measurable g) :
    Event fun u => pinKey p M (f u) < pinKey p M (g u) := by
  let n := 2^Nat.clog 2 M
  have t := (cell_idx p n a).pair (cell_idx p n b)
  exact ((t.test fun z => toLex z.1 < toLex z.2).or
    ((t.test fun z => toLex z.1 = toLex z.2).and (key_lt a b))).cong fun u => by
      conv_rhs => rw [Prod.Lex.lt_iff]
      rfl

lemma ordinalM {K : Ω → Finset Plane} (h : Family Measurable K) (p : Period) (M : ℕ)
    {x : Ω → Plane} (m : Measurable x) :
    Disc fun u => ordinal p M (K u) (x u) :=
  (h.filter (P := fun u y => pinKey p M y < pinKey p M (x u)) (fun _ a => pinKey_lt _ _ a m)).card eqM

def pinAt (p : Period) (M : ℕ) (K : Finset Plane) (i : ℕ) :=
  if h : i < K.card then pin p M K ⟨i,h⟩ else 0

lemma pinM {K : Ω → Finset Plane} (h : Family Measurable K) (p : Period) (M i : ℕ) :
    Measurable fun u => pinAt p M (K u) i := by
  refine h.plane_pick (P := fun u y => ordinal p M (K u) y = i)
    (fun _ m => ordinalM h _ _ m _) ?_ ?_
  · intro u y m e
    rw [← pins p M (K u)] at m
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
    rw [ordinal_pin] at e
    subst i
    unfold pinAt
    rw [dite_eq_left j.isLt]
  intro u hn
  unfold pinAt
  rw [dite_eq_right]
  intro hi
  let j : Fin (K u).card := ⟨i,hi⟩
  exact hn ⟨_,by
    have t := Finset.mem_image_of_mem (pin p M (K u)) (Finset.mem_univ j)
    rw [pins] at t; exact t,ordinal_pin p M _ j⟩

end Orient.Rec.Fibre
