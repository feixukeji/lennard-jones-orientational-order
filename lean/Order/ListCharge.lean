import Order.FibreCharge
import Order.FrameSize
import Order.FrameEnergy
import Order.FrameTest
import Order.InactiveList
import Order.ShortLists

/-! A short correction list contributes to one coordinate where the
discrepancy is largest. Its total charge and its maximal multiplicity
give a uniform 26th moment after summing over the dyadic levels. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol

variable {D : Finset Lattice} {M : ℕ} {a : Params} {U : Correction} {x L K r : ℝ}
    {ζ : Lattice → ℝ}

def listFactor (B : ℝ) := 128*B^2

private lemma pay_one (p : Frame D M) (m : Margin a x) (reg : Regular a.η L U)
    (hb : 1 ≤ listRadius a) (hk : 0 < K) (safe : Protected D (4*listRadius a*r) ζ)
    (lip : ∀ v w, |ζ v - ζ w| ≤ K*distance v w) (X Y : Field M)
    (u : Index D → ℝ) (coord : ∀ j, (X-Y) (p.site j) (slot D j).2 = u j)
    {k : ℕ} (small : (2:ℝ)^k < r)
    (bound : ∀ (i : Sites M) (w v : Field M), ∃ b ∈ Mod.listSites (listRadius a) k,
      |Mod.D₂ (Mod.item a U x k i) w v v| ≤ (4/63:ℝ)^k*‖relative i v b‖^2) :
    let W := X-Y
    let Z := p.lift ζ • W
    let H := fun i : Sites M => Mod.avgH (Mod.item a U x k i) X Y
    let B := listRadius a
    ∃ F : Index D → ℝ, (∀ j, 0 ≤ F j) ∧ (∑ j, F j ≤ Mod.incidenceCost B*(D.card*2:ℕ)) ∧
      (∀ j, F j ≤ Mod.incidenceCost B*4^k) ∧
      ∑ i, H i Z Z ≤ (∑ i, H i W (p.lift ζ • Z)) +
        K^2 * listFactor B * (16/63:ℝ)^k * ∑ j, F j*(u j)^2 := by
  intro W Z H B
  let R := 4*B*r
  let V := (interior D R).image p.atSite
  have bp : 0 < B := zero_lt_one.trans_le hb
  have pr : 0 < r := lt_trans (by positivity) small
  have count : V.card ≤ D.card*2 :=
    card_image_le.trans ((card_le_card (filter_subset _ _)).trans (by omega))
  have near (b) (m : b ∈ Mod.listSites B k) : distance 0 b ≤ R := by
    refine (list_distance bp.le m).trans ?_
    unfold R
    nlinarith only [mul_le_mul_of_nonneg_left small.le bp.le,mul_pos bp pr]
  have view (i) (hi : i ∈ V) (b) (m : b ∈ Mod.listSites B k) :
      ∃ j, p.site j = translation p.pos b i ∧
        ‖W (translation p.pos b i)‖^2 ≤ 2*(u j)^2 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    rw [p.shift]
    obtain ⟨j,e,le⟩ := p.coordinate W ((mem_filter.mp hv).2 b (near b m))
    exact ⟨j,e,by rw [← coord j]; exact le⟩
  obtain ⟨T,F,cap,nn,total,point,price⟩ :=
    Mod.fibre_charge hb p.site V count u W p.pos view
  refine ⟨F,nn,total,point,?_⟩
  have oscillate := (pull_spec p.pos p.base p.fit ζ hk.le safe lip).2.2
  let A := (4/63:ℝ)^k
  let l := K*(2*B*2^k)
  have lp : 0 < l := by unfold l; positivity
  have ap : 0 < A := by unfold A; positivity
  have one (i) (hi : i ∈ V) :
      H i Z Z - H i W (p.lift ζ • Z) ≤ 16*A*l^2*(T i)^2 := by
    refine sub_le_iff_le_add'.mpr (Mod.item_cut m reg ap.le i (bound i)
      X Y (p.lift ζ) lp (cap i hi).1 ?_)
    rintro b mb _ rfl
    exact ⟨(oscillate i b ((near b mb).trans (by unfold R; nlinarith [mul_pos bp pr]))).trans
      (mul_le_mul_of_nonneg_left (list_distance bp.le mb) hk.le), (cap i hi).2 b mb⟩
  apply sub_le_iff_le_add'.mp
  rw [← sum_sub_distrib,← sum_subset (subset_univ V) (by
    intro i _ out
    have z := p.inactive m reg safe near out X Y
    exact sub_eq_zero.mpr (z.1.trans z.2.symm))]
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left price (by positivity : 0 ≤ 16*A*l^2)).trans_eq ?_
  unfold A l listFactor
  rw [mul_pow K,mul_pow (2*B),pow_right_comm (2:ℝ) k 2,
    show (16/63:ℝ) = 4/63*2^2 by norm_num,mul_pow (4/63:ℝ)]
  ring

theorem list_charge (p : Frame D M) (m : Margin a x) (reg : Regular a.η L U)
    (hb : 1 ≤ listRadius a) (hk : 0 < K) (safe : Protected D (4*listRadius a*r) ζ)
    (lip : ∀ v w, |ζ v - ζ w| ≤ K*distance v w) (X Y : Field M)
    (u : Index D → ℝ) (coord : ∀ j, (X-Y) (p.site j) (slot D j).2 = u j)
    {S : Finset ℕ} (short : ∀ k ∈ S, (2:ℝ)^k < r)
    (bound : ∀ k (i : Sites M) (w v : Field M), ∃ b ∈ Mod.listSites (listRadius a) k,
      |Mod.D₂ (Mod.item a U x k i) w v v| ≤ (4/63:ℝ)^k*‖relative i v b‖^2) :
    let W := X-Y
    let Z := p.lift ζ • W
    let H := Mod.avgH (Mod.partialLists a U x S) X Y
    let B := listRadius a
    ∃ G : Index D → ℝ, (∀ j, 0 ≤ G j) ∧
      (∑ j, (G j)^26) ≤ (100*Mod.incidenceCost B)^26*(D.card*2:ℕ) ∧
      H Z Z ≤ H W (p.lift ζ • Z) + K^2*listFactor B*∑ j, G j*(u j)^2 := by
  intro W Z H B
  choose! F nn cap point pay using fun k mem =>
    pay_one p m reg hb hk safe lip X Y u coord (short k mem) (bound k)
  refine ⟨fun j => ∑ k ∈ S, (16/63:ℝ)^k * F k j,fun j =>
    sum_nonneg fun k mem => mul_nonneg (by positivity) (nn k mem j),
    Mod.charge_moment (Mod.incidence_pos B) S F nn cap point,?_⟩
  unfold H
  rw [Mod.partial_chord m reg,Mod.partial_chord m reg]
  refine (sum_le_sum pay).trans_eq ?_
  rw [sum_add_distrib]
  congr 1
  simp only [sum_mul]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold B; ring

end Orient.Vib.Block
