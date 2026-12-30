import Orient.Vib.Mod.Paths
import Orient.Vib.Pin
import Orient.Swap.Str.Doubling

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def rootSite {M : ℕ} (h : 0 < M) : Vib.Sites M :=
  (⟨M/2,by omega⟩,⟨M/2,by omega⟩)

def fullRead {M : ℕ} (h : 0 < M) (u : Field M) := periodic u (rootSite h)

lemma read_period {M : ℕ} (h : 0 < M) (u : Field M) :
    Run.periodField M (fullRead h u) = u := by
  have coord (i : Fin M) :
      (((↑(M/2:ℕ) : ℤ) + (i.val-↑(M/2:ℕ) : ℤ)) % M).toNat = i.val := by
    rw [add_sub_cancel,Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  funext i
  rw [Run.periodField,fullRead,Vib.FinVol.reindex h]
  exact congrArg u (Prod.ext (Fin.ext (coord i.1)) (Fin.ext (coord i.2)))

lemma read_pin {R : ℕ} (h : 0 < 100*R) (u : Field (100*R)) :
    Concrete.mean (pins R) (fullRead h u) = Vib.mean (pinSet R (100*R)) u := by
  let M := 100*R
  let label (i : Vib.Sites M) : Lattice := ((i.1.val:ℤ)-↑(M/2),(i.2.val:ℤ)-↑(M/2))
  have inj : Function.Injective label := by
    intro i k e
    simp only [label,Prod.mk.injEq] at e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have eq : pins R = (pinSet R M).image label := by
    ext v
    rw [pins,mem_filter,around_iff,sub_zero,mem_image]
    constructor
    · rintro ⟨_,lo,hi⟩
      unfold rad at hi
      have size : M = 100*R := rfl
      let i : Fin M := ⟨(v.1+↑(M/2)).toNat,by omega⟩
      let k : Fin M := ⟨(v.2+↑(M/2)).toNat,by omega⟩
      have e : label (i,k) = v := by
        apply Prod.ext <;> simp only [label,i,k] <;> omega
      refine ⟨(i,k),mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
      change 20*R ≤ rad (label (i,k)) ∧ rad (label (i,k)) < 25*R
      rw [e]
      exact ⟨lo,hi⟩
    rintro ⟨i,hi,rfl⟩
    have m : 20*R ≤ rad (label i) ∧ rad (label i) < 25*R := (mem_filter.mp hi).2
    exact ⟨by omega,m⟩
  rw [Concrete.mean,eq,card_image_of_injective _ inj,sum_image inj.injOn]
  change Vib.mean (pinSet R (100*R)) (Run.periodField (100*R) (fullRead h u)) = _
  rw [read_period]

theorem read_gradient {R : ℕ} (h : 0 < 100*R) (u : Field (100*R)) :
    gradient (around 0 (60*R)) (fullRead h u) ≤ 24*Vib.Mod.edges u := by
  let V := around 0 (60*R)
  let quad (v : Lattice) := (decide (v.1 < 0),decide (v.2 < 0))
  let idx (v : Lattice) := Vib.FinVol.translation h v (rootSite h)
  have inj (b : Bool × Bool) : Set.InjOn idx ↑(V.filter fun v => quad v = b) := by
    intro v hv w hw e
    obtain ⟨hv,ev⟩ := mem_filter.mp hv
    obtain ⟨hw,ew⟩ := mem_filter.mp hw
    have same := ev.trans ew.symm
    simp only [quad,Prod.mk.injEq,decide_eq_decide] at same
    simp only [V,around_iff,sub_zero,rad] at hv hw
    exact Vib.Mod.local_inj h (rootSite h) (by omega) (by omega) (by omega) (by omega) e
  unfold gradient edges fullRead
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_product,sum_comm]
  refine le_trans (b := ∑ _j : Fin 6, 4*Vib.Mod.edges u) (sum_le_sum fun j _ => ?_) ?_
  · rw [← sum_fiberwise V quad]
    refine le_trans (b := ∑ _b : Bool × Bool, Vib.Mod.edges u) (sum_le_sum fun b _ => ?_) (by simp)
    refine le_trans (le_of_eq ?_) (Vib.Mod.spoke_sum h u j _ idx (inj b))
    refine sum_congr rfl fun v _ => ?_
    rw [Vib.periodic_comp,Vib.FinVol.reindex h u (rootSite h) v]
    rfl
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end Orient.Swap.Str
