import ReciprocalSums.PrimeSelection.CrossPSettle
import ReciprocalSums.DescentCohomology.CTTone

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossPrime.Triad.Bank.FiniteRow
open ReciprocalSums.EllipticCurves.Tower Finset Filter
open ReciprocalSums.WeilPairing.Clock (Fit)
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index shift shifted pull read_top read_limit read_pull read_map dial)
open ReciprocalSums.DescentCohomology.Artin (clip)
open ReciprocalSums.Selmer (Γ resGal)
open Artin (act act_zero act_add act_mul)
open scoped Classical Topology
local notation "k" => ℚ_[2]
variable {K:Type} [Field K] [CharZero K] {α β:K} {e n h:ℕ}
variable {u:Γ K→*Multiplicative (Index h)} {d:Index h→Geom α β}

lemma art_sub (σ:Γ K) (P Q:Geom α β) : act α β σ (P-Q) = act α β σ P - act α β σ Q :=
  map_sub (G5.CTSk.actHom (stable α β) σ) _ _

variable {A:Type} [AddCommGroup A]
private lemma sum_at {ι:Type} (s:Finset ι) (f:ι→ℕ→A) (j:ℕ) :
    (∑i∈s,f i) j=∑i∈s,f i j:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>rw [sum_insert hi,sum_insert hi,Pi.add_apply,ih]

def charge (α β:K) (t:Γ K→ℕ) (h:ℕ) (σ:Γ K) :
    (Index h→Geom α β)→+(Index h→Geom α β) where
  toFun d i:=act α β σ (d (i-t σ))-d i
  map_zero':=by funext;simp
  map_add' x y:=by funext i;simp only [Pi.add_apply,act_add,add_sub_add_comm]

def paint (α β:K) (t:Γ K→ℕ) (h n:ℕ) : (Index h→Geom α β)→+Row α β where
  toFun d σ:=ReciprocalSums.DescentCohomology.Bank.FiniteRow.read n (charge α β t h σ d)
  map_zero':=by funext;simp
  map_add' x y:=by funext σ;simp only [map_add] <;> rfl

theorem change_clock (t:Γ K→ℕ) (n:ℕ) (σ:Γ K) {v:ℕ→Geom α β}
    (hv:∀j,n≤j→v j=0) :
    ((1+shift (Geom α β))^(t σ)) (G5.CTSk.actHom (stable α β) σ ∘ v)=skew α β t n σ v:=by
  have hk:((shift (Geom α β))^n) (G5.CTSk.actHom (stable α β) σ ∘ v)=0:=by
    funext j
    rw [shifted,Function.comp_apply,hv _ (by omega),map_zero]
    rfl
  cases n with
  | zero =>
    have hv':v=0:=funext fun i=>hv i (by omega)
    rw [hv',map_zero,show G5.CTSk.actHom (stable α β) σ ∘ (0:ℕ→Geom α β)=0 from funext (fun _=>map_zero _),map_zero]
  | succ n =>
    rw [clip _ _ hk _]
    funext j
    rw [sum_at,skew_apply]
    simp only [Pi.smul_apply,shifted,Function.comp_apply] <;> rfl

theorem paint_top (t:Γ K→ℕ) (n:ℕ) (d:Index h→Geom α β) (σ:Γ K) :
    paint α β t h (n+1) d σ n=act α β σ (∑i,d i)-∑i,d i:=by
  change ReciprocalSums.DescentCohomology.Bank.FiniteRow.read (n+1) (charge α β t h σ d) n=_
  rw [read_top]
  change ∑i:Index h,(G5.CTSk.actHom (stable α β) σ (d (i-t σ))-d i)=G5.CTSk.actHom (stable α β) σ _-_
  rw [sum_sub_distrib,map_sum]
  exact congrArg (·-∑i,d i)
    ((Equiv.subRight (t σ:Index h)).sum_comp (fun i=>G5.CTSk.actHom (stable α β) σ (d i)))

theorem dial_kill (hV:∀σ i,act α β σ (((2:ℕ)^e • d) i)=
    ((2:ℕ)^e • d) (i+(u σ).toAdd)) (σ:Γ K) (i:Index h) :
    (2:ℕ)^e • charge α β (dial u) h σ d i=0:=by
  rw [←Pi.smul_apply,←map_nsmul]
  change act α β σ (((2:ℕ)^e • d) (i-(u σ).toAdd.val))-((2:ℕ)^e • d) i=0
  rw [ZMod.natCast_zmod_val,hV,sub_add_cancel,sub_self]

theorem dial_law (u:Γ K→*Multiplicative (Index h)) (d:Index h→Geom α β)
    (σ τ:Γ K) :
    charge α β (dial u) h (σ*τ) d =
      pull (dial u σ:Index h) (G5.CTSk.actHom (stable α β) σ ∘ charge α β (dial u) h τ d)+
        charge α β (dial u) h σ d:=by
  funext i
  change act α β (σ*τ) (d (i-(u (σ*τ)).toAdd.val))-d i=
    act α β σ (act α β τ (d (i-(u σ).toAdd.val-(u τ).toAdd.val))-d (i-(u σ).toAdd.val))+
      (act α β σ (d (i-(u σ).toAdd.val))-d i)
  have he : (u (σ*τ)).toAdd=(u σ).toAdd+(u τ).toAdd:=
    congrArg Multiplicative.toAdd (map_mul u σ τ)
  simp only [ZMod.natCast_zmod_val,he,sub_add_eq_sub_sub,act_mul,art_sub,sub_add_sub_cancel]

theorem dial_loc (hu:Loc u) (d:Index h→Geom α β) :
    Loc (fun σ=>charge α β (dial u) h σ d):=by
  intro σ
  have hx:∀ᶠ τ:Γ K in 𝓝 σ,∀i:Index h,
      act α β τ (d i)=act α β σ (d i):=eventually_all.mpr fun i=>loc_act (d i) σ
  filter_upwards [hu σ,hx] with τ hτ he
  funext i
  change act α β τ (d (i-(u τ).toAdd.val))-d i=
    act α β σ (d (i-(u σ).toAdd.val))-d i
  rw [hτ,he]

theorem tone (hh:e+n≤h) (hu:Loc u)
    (hV:∀σ i,act α β σ (((2:ℕ)^e • d) i)=((2:ℕ)^e • d) (i+(u σ).toAdd)) :
    Ready ⊤ (dial u) n e (paint α β (dial u) h n d):=by
  have hc:=dial_kill hV
  refine ⟨fun σ _=>?_,fun j σ=>?_,fun σ _ τ _=>?_⟩
  · change Fit n e (ReciprocalSums.DescentCohomology.Bank.FiniteRow.read n (charge α β (dial u) h σ d))
    refine ⟨fun j hj=>read_limit _ hj,fun j=>?_⟩
    rw [←Pi.smul_apply,←map_nsmul,
      show (2:ℕ)^e • charge α β (dial u) h σ d=0 from funext (hc σ),map_zero]
    rfl
  · exact (dial_loc hu d σ).mono fun τ ht=>congrArg (fun v=>ReciprocalSums.DescentCohomology.Bank.FiniteRow.read n v j) ht
  have hs:∀i,(2:ℕ)^e • (G5.CTSk.actHom (stable α β) σ ∘ charge α β (dial u) h τ d) i=0:=by
    intro i
    rw [Function.comp_apply,←map_nsmul,hc,map_zero]
  change ReciprocalSums.DescentCohomology.Bank.FiniteRow.read n (charge α β (dial u) h (σ*τ) d)=
    skew α β (dial u) n σ (ReciprocalSums.DescentCohomology.Bank.FiniteRow.read n (charge α β (dial u) h τ d))+
      ReciprocalSums.DescentCohomology.Bank.FiniteRow.read n (charge α β (dial u) h σ d)
  rw [dial_law,map_add,read_pull hh hs,read_map,
    change_clock (dial u) n σ (fun _ hj=>read_limit _ hj)]

theorem tone_at {α β:ℚ} (pk:Packet α β) (F:K→+*k) (t:Γ K→ℕ) (n:ℕ) (d:Index h→Geom (α:K) (β:K)) :
    locate pk F (paint (α:K) (β:K) t h n d)=ReciprocalSums.DescentCohomology.Bank.FiniteRow.paint ((β/α:ℚ):k) (t ∘ resGal F) h n (place pk F ∘ d):=by
  funext σ
  have hor:ReciprocalSums.DescentCohomology.Bank.FiniteRow.charge ((β/α:ℚ):k) (t ∘ resGal F) h σ (place pk F ∘ d)=
      place pk F ∘ charge (α:K) (β:K) t h (resGal F σ) d:=by
    funext i
    change ReciprocalSums.Selmer.act ((β/α:ℚ):k) σ (place pk F (d (i-t (resGal F σ))))-place pk F (d i)=
      place pk F (act (α:K) (β:K) (resGal F σ) (d (i-t (resGal F σ)))-d i)
    rw [map_sub,place_act]
  change place pk F ∘ ReciprocalSums.DescentCohomology.Bank.FiniteRow.read n (charge (α:K) (β:K) t h (resGal F σ) d)=
    ReciprocalSums.DescentCohomology.Bank.FiniteRow.read n (ReciprocalSums.DescentCohomology.Bank.FiniteRow.charge ((β/α:ℚ):k) (t ∘ resGal F) h σ (place pk F ∘ d))
  rw [hor,read_map]

theorem tone_tip (u:Γ K→*Multiplicative (Index h))
    (d:Index h→Geom α β) (n:ℕ)
    (P:Geom α β) (hp:(2:ℕ)^e • (∑i,d i)=(2:ℕ)^e • P)
    (hq:∀σ,act α β σ P=P) :
    ∃Q:Geom α β,(2:ℕ)^e • Q=0 ∧ ∀σ,paint α β (dial u) h (n+1) d σ n=act α β σ Q-Q:=by
  refine ⟨(∑i,d i)-P,by rw [smul_sub,hp,sub_self],fun σ=>?_⟩
  rw [paint_top,art_sub,hq]
  abel


theorem still_tip (u:Γ K→*Multiplicative (Index h))
    (d:Index h→Geom α β) (n v a:ℕ) (ha:Odd a)
    (hp:a • ((2:ℕ)^v • ((2:ℕ)^e • ∑i,d i))=0)
    (hq:∀σ,act α β σ ((2:ℕ)^e • ∑i,d i)=((2:ℕ)^e • ∑i,d i)) :
    ∃Q:Geom α β,(2:ℕ)^e • Q=0 ∧
      ∀σ,((2:ℕ)^v • paint α β (dial u) h (n+1) d) σ n=act α β σ Q-Q:=by
  let J:=(2:ℕ)^e
  let X:=(2:ℕ)^v • ((2:ℕ)^e • ∑i,d i)
  have hc:J.Coprime a:=(Nat.coprime_two_left.mpr ha).pow_left _
  have hz:(J:ℤ)*Nat.gcdA J a+(a:ℤ)*Nat.gcdB J a=1:=
    (Nat.gcd_eq_gcd_ab J a).symm.trans (by rw [hc.gcd_eq_one,Nat.cast_one])
  have he:J • (Nat.gcdA J a • X)=X:=by
    have hh:=congrArg (fun z:ℤ=>z • X) hz
    change a • X=0 at hp
    simp only [add_smul,mul_smul,Nat.cast_smul_eq_nsmul,
      smul_comm a (Nat.gcdB J a),hp,smul_zero,add_zero,one_smul] at hh
    exact hh
  rw [←map_nsmul]
  apply tone_tip u _ n (Nat.gcdA J a • X)
  · change (2:ℕ)^e • (∑i,(2:ℕ)^v • d i)=(2:ℕ)^e • (Nat.gcdA J a • X)
    rw [←Finset.smul_sum,smul_comm ((2:ℕ)^e) ((2:ℕ)^v)]
    exact he.symm
  intro σ
  change G5.CTSk.actHom (stable α β) σ (Nat.gcdA J a • ((2:ℕ)^v • ((2:ℕ)^e • ∑i,d i)))=_
  rw [map_zsmul,map_nsmul,show G5.CTSk.actHom (stable α β) σ ((2:ℕ)^e • ∑i,d i)=_ from hq σ]

end ReciprocalSums.CrossPrime.Triad.Bank.FiniteRow
end
