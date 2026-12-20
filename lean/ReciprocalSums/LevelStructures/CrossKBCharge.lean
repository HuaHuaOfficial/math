import ReciprocalSums.LevelStructures.CrossKBLow
import ReciprocalSums.LevelStructures.CrossKBOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad ι closureMap resGal over_base emb_zero Cuts)
open ReciprocalSums.EllipticCurves (Site atSite placeMap)
open ReciprocalSums.EllipticCurves.Tower Filter Finset
open ReciprocalSums.Frobenius (GI)
open scoped Classical Topology

open ReciprocalSums.WeilPairing.Descent (Split Cycle Core dyadic_core)
open ReciprocalSums.WeilPairing (Symbols UnitsAdd push times_nat twistedMap)
open ReciprocalSums.WeilPairing.Clock (Fit Dual headStep turn turn_zero turn_step turn_period turn_add loc_sum)
open Artin (act act_zero act_add act_one)
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {n e a:ℕ}
variable {x:ℕ→Geom α β} {C D:Row α β}

private theorem from_top {l:ℕ} (hn:l<n) (hx:∀i,l < i → x i=0)
    (s:Γ K→ℕ) (g:Γ K) (j:ℕ) (hj:l≤j) :
    skew α β s n g x j=act α β g (x j):=by
  rw [skew_apply,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [Nat.choose_zero_right,one_smul,add_zero]
  intro i _ hi
  rw [hx (j+i) (by omega),act_zero,nsmul_zero]

private theorem shorten (hs:Dual H t s n e) (hd:Ready H s n e D)
    (ha:Charge α β H e a) {l:ℕ} (hl:l<n)
    (hz:∀g∈H,∀i,l < i → D g i=0) :
    ∃x:ℕ→Geom α β,Fit n e x ∧ Ready H s n e (((2:ℕ)^a) • D-ReciprocalSums.CrossPrime.Triad.Bank.edge α β s n x) ∧
      ∀g∈H,∀i,l ≤ i → (((2:ℕ)^a) • D-ReciprocalSums.CrossPrime.Triad.Bank.edge α β s n x) g i=0:=by
  have hv (g:Γ K) (hg:g∈H) (f:Γ K) (hf:f∈H) :
      D (g*f) l=D g l+act α β g (D f l):=by
    rw [hd.law g hg f hf,Pi.add_apply,from_top hl (hz f hf) s g l le_rfl,add_comm]
  obtain ⟨P,hp,eq⟩:=ha (fun g=>D g l) hv
    (fun g hg=>(hd.support g hg).kill l) (hd.loc l)
  let y:ℕ→Geom α β:=fun i=>if i=l then P else 0
  have hy (i:ℕ) (hi:l < i) : y i=0:=if_neg hi.ne'
  have hfy:Fit n e y:=by
    refine ⟨fun i hi=>hy i (by omega),fun i=>?_⟩
    by_cases h:i=l
    · simpa only [y,if_pos h] using hp
    rw [show y i=0 from if_neg h,nsmul_zero]
  refine ⟨y,hfy,(hd.scale _).subtract (ready_edge hs hfy),fun g hg i hi=>?_⟩
  change (2:ℕ)^a • D g i- (skew α β s n g y i-y i)=0
  rw [from_top hl hy s g i hi]
  rcases hi.eq_or_lt with h|h
  · subst i
    rw [show y l=P from if_pos rfl]
    exact sub_eq_zero.mpr (eq g hg).symm
  rw [hy i h,hz g hg i h,nsmul_zero,act_zero,sub_zero,sub_zero]

theorem partial_charge (hs:Dual H t s n e) (ha:Charge α β H e a)
    {l:ℕ} (hl:l≤n) (hd:Ready H s n e D) (hz:∀g∈H,∀i,l ≤ i → D g i=0) :
    ∃x:ℕ→Geom α β,Fit n e x ∧
      ∀g∈H,skew α β s n g x-x=((2:ℕ)^(l*a)) • D g:=by
  induction l generalizing D with
  | zero=>
    refine ⟨0,Fit.zero,fun g hg=>?_⟩
    have hy:D g=0:=funext fun j=>hz g hg j (Nat.zero_le _)
    rw [hy,nsmul_zero,map_zero,sub_zero]
  | succ l ih=>
    obtain ⟨x,hx,hw,hw'⟩:=shorten hs hd ha (show l<n from hl) hz
    obtain ⟨y,hy,eq⟩:=ih (by omega) hw hw'
    refine ⟨y+((2:ℕ)^(l*a)) • x,hy.add (hx.scale _),fun g hg=>?_⟩
    have H':=eq g hg
    change skew α β s n g y-y=(2:ℕ)^(l*a) • (((2:ℕ)^a) • D g-(skew α β s n g x-x)) at H'
    rw [Nat.succ_mul,pow_add,mul_smul,map_add,map_nsmul]
    rw [nsmul_sub,nsmul_sub] at H'
    calc
      _=skew α β s n g y-y+
        ((2:ℕ)^(l*a) • skew α β s n g x-(2:ℕ)^(l*a) • x):=by abel
      _=_:=by rw [H',sub_add_cancel]

theorem charge_row (hs:Dual H t s n e) (hd:Ready H s n e D) (ha:Charge α β H e a) :
    ∃x:ℕ→Geom α β,Fit n e x ∧ ∀g∈H,
      ((2:ℕ)^(n*a)) • D g=skew α β s n g x-x:=by
  obtain ⟨x,hx,h⟩:=partial_charge hs ha le_rfl hd (fun g hg=>(hd.support g hg).tail)
  exact ⟨x,hx,fun g hg=>(h g hg).symm⟩

theorem charge_cup (hα:α≠0) (hm:β≠0) (hl:α≠β) (hs:Dual H t s n e)
    (hc:Ready H t n e C) (hd:Ready H s n e D)
    (ha:Charge α β H e a) {b:ℕ} (hb:n*a≤b) :
    Split H (2^e) (mix hα hm hl s n e C (((2:ℕ)^b) • D)):=by
  obtain ⟨x,hx,h⟩:=charge_row hs hd ha
  apply wall_right hα hm hl hs hc (hx.scale ((2:ℕ)^(b-n*a)))
  intro g hg
  change ((2:ℕ)^b) • D g=_
  rw [map_nsmul,←nsmul_sub,←h g hg,←mul_smul,←pow_add,Nat.sub_add_cancel hb]


end ReciprocalSums.CrossPrime.Triad.Bank
end
