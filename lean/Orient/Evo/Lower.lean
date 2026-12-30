import Orient.Evo.Low.Weight
import Orient.Evo.Low.Rows
import Orient.Evo.Low.Trigger
import Orient.Evo.Low.Smooth

noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete Low

def Agreement (r : Run) (j : ℕ) (p : Period) :=
  ∀ u : Field (r.a.M j), r.complete j (r.spacing j) (r.a.M j) u ≠ ⊤ →
    ∀ x : Plane, let y := placeField r j p u x
                 let X := physical p y
                 separated p r.a.η X → hardFactor r.a.η p X = 1 → X.card = r.a.M j ^ 2 →
                 SmoothBound r j p X u ∧
                 (∀ i < j, ∀ z ∈ X, trigger r.a (r.spacing i) i (Concrete.support p X) z = 0) ∧
                 (∀ i k, k ≤ r.a.topBit j → r.gate p X (p.wrap (y i)) k ≠ 0 →
                   (r.args p X (p.wrap (y i)) k).Perm (Rows r j u i k))

theorem partitionLower_of_agreement (h : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j → FreeEnergy r j →
      ∀ p, r.reference j p → Agreement r j p) : PartitionLower D := by
  apply partitionLower_of_event
  intro _ w
  filter_upwards [h w,small_event w,available w] with a ag sm av
  intro ha v c U hu j input sp g f p ref
  refine supports (r := run a U) v c sm sp f ref rfl ?_
  intro u fin x X sep hard card
  obtain ⟨smooth,triggered,perm⟩ := ag ha v c U hu j input sp g f p ref u fin x sep hard card
  refine Low.compare g (reference_minL av sp ref) sep hard card fin rfl ?_ perm smooth
  intro i hi
  apply exit_zero a U _ (triggered i hi)
  intro z hz
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
  rfl

def SmoothAgreement (r : Run) (j : ℕ) (p : Period) :=
  ∀ u : Field (r.a.M j), r.complete j (r.spacing j) (r.a.M j) u ≠ ⊤ →
    ∀ x : Plane, let X := physical p (placeField r j p u x)
                 separated p r.a.η X → hardFactor r.a.η p X = 1 → X.card = r.a.M j ^ 2 →
                 SmoothBound r j p X u

lemma agreement {r : Run} {j : ℕ} {p : Period}
    (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a) (fine : Fine r.a)
    (s : r.Spaced j) (ref : r.reference j p)
    (en : r.convexEnergy = convexEnergy r.a)
    (gg : r.gate = Concrete.gate r.a r.spacing) (cc : r.contrasts = contrasts r.a r.spacing)
    (smooth : SmoothAgreement r j p) : Agreement r j p := by
  let a := r.a
  have hr : 0 < r.a.R j := by
    by_contra! n
    have l := p.pos
    rw [ref] at l
    simp [Params.M,Nat.eq_zero_of_le_zero n] at l
  let _ : NeZero (r.a.M j) := ⟨by unfold Params.M; positivity⟩
  intro u fin x y X sep hard card
  refine ⟨smooth u fin x sep hard card,?_⟩
  rw [Run.complete,en] at fin
  have b := v.2.2.2.2.2.2.2.1
  have edge := edges (j := j) (U := r.zeroBit j) (l := r.spacing j) (v := u) b c.1 fin
  let Y := net r j p u x
  have reg (i : ℕ) (hi : i ≤ j) : RegularNet Y (r.spacing i) p.angle a.τ := by
    have l : 16*a.η ≤ r.spacing i := sm.2.2 _ (s.1 i hi).1
    exact ⟨by linarith [v.2.2.1],v.2.2.2.2.2.2.1,fine.1,
      net_close c.1 b (drift_small v sm fine s hi) edge x⟩
  have supp : Concrete.support p X = range Y := support_net ref u x
  constructor
  · intro i hi z hz
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w,_,e⟩ := wrap_index ref u x k
    change trigger a (r.spacing i) i (Concrete.support p X) (p.wrap (placeField r j p u x k),∅) = 0
    rw [e,supp]
    exact (reg i hi.le).no_trigger i w
  intro i k hk gate
  have t : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ hk
    exact Nat.zero_le _
  obtain ⟨w,hw,e⟩ := wrap_index ref u x i
  rw [gg] at gate
  change gateOn (Concrete.support p X) (r.spacing (birth a k)) a.τ
    (p.wrap (placeField r j p u x i)) (2^k) ≠ 0 at gate
  rw [supp,e] at gate
  obtain ⟨m,d⟩ := (reg _ t).chosen w gate
  have q := rows_perm (r := r) (j := j) (p := p) (u := u) (x := x) (i := m) (k := k) d
  rw [hw] at q
  rw [Run.args,cc]
  change (List.map (fun w => Real.sqrt (2^k)*w/r.a.b)
    (lengths (chart (Concrete.support p X) (r.spacing (birth a k)) a.τ
      (p.wrap (placeField r j p u x i)) (2^k)) 0 k)).Perm _
  rw [supp,e]
  exact q

theorem partitionLower_of_smooth (h : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j → FreeEnergy r j →
      ∀ p, r.reference j p → SmoothAgreement r j p) : PartitionLower D := by
  apply partitionLower_of_agreement
  intro w
  filter_upwards [h w,small_event w,fine_event w] with a d sm f
  intro ha v c U hu j input sp g e p ref
  exact agreement (r := run a U) v c sm f sp ref rfl rfl rfl (d ha v c U hu j input sp g e p ref)

lemma smooth_agreement {r : Run} {j : ℕ} {p : Period}
    (v : r.a.Valid) (c : r.a.Cold) (a : Numeric r.a) (sm : Small r.a) (fine : Fine r.a)
    (tail : TailSmall r.a) (sc : Scales r.a) (av : Available r.a) (input : r.Input j)
    (s : r.Spaced j) (ref : r.reference j p) (en : r.convexEnergy = convexEnergy r.a)
    (e : r.site = site r.a) : SmoothAgreement r j p := by
  have hr : 0 < r.a.R j := by
    by_contra! n
    have l := p.pos
    rw [ref] at l
    simp [Params.M,Nat.eq_zero_of_le_zero n] at l
  let _ : NeZero (r.a.M j) := ⟨by unfold Params.M; positivity⟩
  have hb : r.a.budget j ≤ 1 :=
    (mul_le_of_le_one_right v.2.2.2.2.2.2.2.2.2.2.1.le
      (sub_le_self _ (by positivity))).trans a.reserve
  intro u fin x X _ _ card
  rw [Run.complete,en] at fin
  exact Low.smooth_bound v c sm fine s tail ref sc input (reference_minL av s ref) hb e
    (edges v.2.2.2.2.2.2.2.1 c.1 fin) x card

end Orient.Evo

namespace Orient
open Evo Evo.Low Concrete

theorem partitionLower : PartitionLower D := by
  apply partitionLower_of_smooth
  intro w
  filter_upwards [small_event w,fine_event w,tail_small w,scales w,available w]
    with a sm f t sc av
  intro ha v c U _ j input sp _ _ p ref
  exact smooth_agreement (r := run a U) v c ha sm f t sc av input sp ref rfl rfl

end Orient
