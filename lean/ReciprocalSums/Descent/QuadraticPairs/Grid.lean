import ReciprocalSums.WeilPairing.Euler

/-! Discreteness for one true odd-place orbit.  A ramified square-root
flip kills the possible dyadic denominator in the norm.  It is enough
that a finite 2-power clock fixes the actual coordinate on its kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Odd
open ReciprocalSums.Selmer Filter Finset ReciprocalSums.DescentCohomology.Tame IsUltrametricDist
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "A" => PadicAlgCl p
local notation "G" => Γ ℚ_[p]
variable {B:Type} [Group B] [Finite B] {h:ℕ}

def Gentle (g:G) : Prop:=∀z:A,‖z‖≤1→‖g z-z‖<1

theorem two (ho:p≠2): ‖(2:A)‖=1:=by
  have h:‖(2:K)‖=1:=by
    simpa using (Padic.norm_natCast_eq_one_iff (p:=p) (n:=2)).mpr
      ((Nat.coprime_primes hp.out Nat.prime_two).mpr ho)
  have hv:=PadicAlgCl.norm_extends p (2:K)
  change ‖ι K 2‖=‖(2:K)‖ at hv
  rw [map_ofNat,h] at hv
  exact hv

theorem close_fix {x y:A} {g:G} (ho:p≠2) (hg:Gentle (p:=p) g) (hx:g x=x) (hn:‖x‖=‖y‖)
    (hy:g (y^2)=y^2) : g y=y:=by
  by_cases h:y=0
  · rw [h,map_zero]
  rw [map_pow] at hy
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hy).resolve_right fun h' =>?_
  have hh:‖x/y‖=1:=by rw [norm_div,hn,div_self (norm_ne_zero_iff.mpr h)]
  have hs:=hg _ hh.le
  rw [map_div₀,hx,h',div_neg,show -(x/y)-x/y= -(2*(x/y)) by ring,norm_neg,norm_mul,
    two ho,hh,one_mul] at hs
  exact lt_irrefl _ hs

theorem clock_norm {x:A} (w:G→*B) (hw:Nat.card B=2^h)
    (hs:∀σ:G,w σ=1→σ x=x) :
    ∃(j:ℕ) (v:K),‖x‖^(2^j:ℕ)=‖v‖:=by
  let _:=Fintype.ofFinite w.range
  choose a ha using w.rangeRestrict_surjective
  let z (i:w.range):A:=a i x
  have e (u v:G) (he:w.rangeRestrict u=w.rangeRestrict v):u x=v x:=by
    have eq:w (v⁻¹*u)=1:=by rw [map_mul,map_inv,show w u=w v from congrArg Subtype.val he,inv_mul_cancel]
    have hu:=congrArg v (hs _ eq)
    rw [←AlgEquiv.mul_apply,mul_inv_cancel_left] at hu
    exact hu
  have hz (σ:G) (i:w.range) : σ (z i)=z (w.rangeRestrict σ*i):=by
    exact e (σ*a i) _ (by rw [map_mul,ha,ha])
  have hZ (σ:G) : σ (∏i,z i)=∏i,z i:=by
    simp only [map_prod,hz]
    exact Equiv.prod_comp (Equiv.mulLeft (w.rangeRestrict σ)) z
  obtain ⟨v,hv⟩:=(InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=K) _).mpr hZ
  obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp
    (show Nat.card w.range ∣ 2^h by rw [←hw];exact Subgroup.card_subgroup_dvd_card _)
  rw [Nat.card_eq_fintype_card] at hj
  refine ⟨j,v,?_⟩
  rw [←PadicAlgCl.norm_extends p v,hv,norm_prod]
  have hz' (i:w.range):‖z i‖=‖x‖:=(spectralNorm_eq_of_equiv (a i) x).symm
  simp only [hz',prod_const,card_univ,hj]

theorem erase_den {x y:A} {g:G} (ho:p≠2) (hg:Gentle (p:=p) g) (hy:y^2=(p:A)) (hf:g y= -y) (hx:g x=x)
    {j a:ℕ} (H:‖x‖^(2^j:ℕ)=‖(p:A)‖^a) :
    ∃k:ℕ,‖x‖=‖(p:A)‖^k:=by
  induction j generalizing a with
  | zero => exact ⟨a,by simpa using H⟩
  | succ j ih =>
    rw [pow_succ, pow_mul] at H
    rcases Nat.even_or_odd a with h|h
    · obtain ⟨k,rfl⟩:=h
      rw [pow_add,←sq] at H
      exact ih ((pow_left_inj₀ (by positivity) (by positivity)
        (show (2:ℕ)≠0 by decide)).mp H)
    exfalso
    have h₀:y≠0:=by
      intro e
      rw [e,zero_pow (by decide : (2:ℕ)≠0)] at hy
      exact (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:A)≠0) hy.symm
    have he:‖x^(2^j:ℕ)‖=‖y^a‖:=by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (show (2:ℕ)≠0 by decide)).mp
      rw [norm_pow,H,←norm_pow,←norm_pow,←pow_mul,mul_comm a 2,pow_mul,hy]
    have hs:g (y^a)= -(y^a):=by rw [map_pow,hf,h.neg_pow]
    have hq:=close_fix ho hg (show g (x^(2^j:ℕ))=x^(2^j:ℕ) by rw [map_pow,hx]) he
      (by rw [map_pow,hs,neg_sq])
    exact (pow_ne_zero a h₀) ((CharZero.neg_eq_self_iff.mp (hs.symm.trans hq)))

theorem grid {x y:A} {g:G} (w:G→*B) (hw:Nat.card B=2^h) (hs:∀σ:G,w σ=1→σ x=x)
    (ho:p≠2) (hg:Gentle (p:=p) g) (hy:y^2=(p:A)) (hf:g y= -y) (hgw:w g=1)
    (hx:0<‖x‖) (hm:‖x‖<1) : ∃k:ℕ,‖x‖=‖(p:A)‖^k:=by
  obtain ⟨j,v,hv⟩:=clock_norm w hw hs
  have hpos:0<‖v‖:=(pow_pos hx _).trans_eq hv
  have hlt:‖v‖<1:=hv.symm.trans_lt (pow_lt_one₀ hx.le hm (by positivity))
  have hnorm:=Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.mp hpos)
  have hv':0<v.valuation:=by
    by_contra! hneg
    exact hlt.not_ge ((one_le_zpow₀ (by exact_mod_cast hp.out.one_lt.le : 1≤(p:ℝ))
      (neg_nonneg.mpr hneg)).trans_eq hnorm.symm)
  apply erase_den ho hg hy hf (hs g hgw) (j:=j) (a:=v.valuation.toNat)
  rw [hv,hnorm,←map_natCast (algebraMap K A) p,PadicAlgCl.norm_extends,
    Padic.norm_p,←zpow_neg_one,←zpow_natCast,Int.toNat_of_nonneg hv'.le,←zpow_mul,neg_one_mul]

end ReciprocalSums.EllipticCurves.Tower.Binary.Odd
end
