import ReceiverLocalSwitch
import ReceiverLocalAugment

/-!
# Painting a finite Kummer table over the actual number field

Only the row *after* taking a coboundary is reduced modulo the finite
cyclic period. The division points themselves need not be torsion.
At each selected dyadic embedding the complete row commutes with the
point map, not just its augmentation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsCT.Bank.FiniteRow
open DotsCurve AstraSelmer DotsCurve.Tower DotsWeil.Clock Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
variable {K:Type} [Field K] [CharZero K] {m:K} {e n h:ℕ}
variable {u:Γ K→*Multiplicative (Index h)} {d:Index h→Geom m}

def dial (u:Γ K→*Multiplicative (Index h)) (σ:Γ K) : ℕ := (u σ).toAdd.val

theorem dial_kill (hV:∀σ i,act m σ (((2:ℕ)^e • d) i)=
    ((2:ℕ)^e • d) (i+(u σ).toAdd)) (σ:Γ K) (i:Index h) :
    (2:ℕ)^e • charge m (dial u) h σ d i=0:=by
  rw [←Pi.smul_apply,←map_nsmul]
  change act m σ (((2:ℕ)^e • d) (i-(u σ).toAdd.val))-((2:ℕ)^e • d) i=0
  rw [ZMod.natCast_zmod_val,hV,sub_add_cancel,sub_self]

theorem dial_law (u:Γ K→*Multiplicative (Index h)) (d:Index h→Geom m)
    (σ τ:Γ K) :
    charge m (dial u) h (σ*τ) d =
      pull (dial u σ:Index h) (actHom m σ ∘ charge m (dial u) h τ d)+
        charge m (dial u) h σ d:=by
  funext i
  change act m (σ*τ) (d (i-(u (σ*τ)).toAdd.val))-d i=
    act m σ (act m τ (d (i-(u σ).toAdd.val-(u τ).toAdd.val))-d (i-(u σ).toAdd.val))+
      (act m σ (d (i-(u σ).toAdd.val))-d i)
  have he : (u (σ*τ)).toAdd=(u σ).toAdd+(u τ).toAdd:=
    congrArg Multiplicative.toAdd (map_mul u σ τ)
  simp only [ZMod.natCast_zmod_val,he,sub_add_eq_sub_sub,act_mul,act_sub,sub_add_sub_cancel]

theorem dial_loc (hu:Loc u) (d:Index h→Geom m) :
    Loc (fun σ=>charge m (dial u) h σ d):=by
  intro σ
  have hx:∀ᶠ τ:Γ K in 𝓝 σ,∀i:Index h,
      act m τ (d i)=act m σ (d i):=eventually_all.mpr fun i=>loc_act (d i) σ
  filter_upwards [hu σ,hx] with τ hτ he
  funext i
  change act m τ (d (i-(u τ).toAdd.val))-d i=
    act m σ (d (i-(u σ).toAdd.val))-d i
  rw [hτ,he]

theorem tone (hh:e+n≤h) (hu:Loc u)
    (hV:∀σ i,act m σ (((2:ℕ)^e • d) i)=((2:ℕ)^e • d) (i+(u σ).toAdd)) :
    Ready ⊤ (dial u) n e (paint m (dial u) h n d):=by
  have hc:=dial_kill hV
  refine ⟨fun σ _=>?_,fun j σ=>?_,fun σ _ τ _=>?_⟩
  · change Fit n e (read n (charge m (dial u) h σ d))
    refine ⟨fun j hj=>read_limit _ hj,fun j=>?_⟩
    rw [←Pi.smul_apply,←map_nsmul,
      show (2:ℕ)^e • charge m (dial u) h σ d=0 from funext (hc σ),map_zero]
    rfl
  · exact (dial_loc hu d σ).mono fun τ ht=>congrArg (fun v=>read n v j) ht
  have hs:∀i,(2:ℕ)^e • (actHom m σ ∘ charge m (dial u) h τ d) i=0:=by
    intro i
    rw [Function.comp_apply,←map_nsmul,hc,map_zero]
  change read n (charge m (dial u) h (σ*τ) d)=
    skew m (dial u) n σ (read n (charge m (dial u) h τ d))+
      read n (charge m (dial u) h σ d)
  rw [dial_law,map_add,read_pull hh hs,read_map,
    change_clock (dial u) n σ (fun _ hj=>read_limit _ hj)]

theorem tone_at {m:ℚ} (F:K→+*k) (t:Γ K→ℕ) (n:ℕ) (d:Index h→Geom (m:K)) :
    locate m F (paint (m:K) t h n d)=paint (m:k) (t ∘ resGal F) h n (place m F ∘ d):=by
  funext σ
  have hor:charge (m:k) (t ∘ resGal F) h σ (place m F ∘ d)=
      place m F ∘ charge (m:K) t h (resGal F σ) d:=by
    funext i
    change act (m:k) σ (place m F (d (i-t (resGal F σ))))-place m F (d i)=
      place m F (act (m:K) (resGal F σ) (d (i-t (resGal F σ)))-d i)
    rw [map_sub,place_act]
  change place m F ∘ read n (charge (m:K) t h (resGal F σ) d)=
    read n (charge (m:k) (t ∘ resGal F) h σ (place m F ∘ d))
  rw [hor,read_map]

theorem tone_tip (u:Γ K→*Multiplicative (Index h))
    (d:Index h→Geom m) (n:ℕ)
    (P:Geom m) (hp:(2:ℕ)^e • (∑i,d i)=(2:ℕ)^e • P)
    (hq:∀σ,act m σ P=P) :
    ∃Q:Geom m,(2:ℕ)^e • Q=0 ∧ ∀σ,paint m (dial u) h (n+1) d σ n=act m σ Q-Q:=by
  refine ⟨(∑i,d i)-P,by rw [smul_sub,hp,sub_self],fun σ=>?_⟩
  rw [paint_top,act_sub,hq]
  abel


theorem still_tip (u:Γ K→*Multiplicative (Index h))
    (d:Index h→Geom m) (n v a:ℕ) (ha:Odd a)
    (hp:a • ((2:ℕ)^v • ((2:ℕ)^e • ∑i,d i))=0)
    (hq:∀σ,act m σ ((2:ℕ)^e • ∑i,d i)=((2:ℕ)^e • ∑i,d i)) :
    ∃Q:Geom m,(2:ℕ)^e • Q=0 ∧
      ∀σ,((2:ℕ)^v • paint m (dial u) h (n+1) d) σ n=act m σ Q-Q:=by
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
  change actHom m σ (Nat.gcdA J a • ((2:ℕ)^v • ((2:ℕ)^e • ∑i,d i)))=_
  rw [map_zsmul,map_nsmul,show actHom m σ ((2:ℕ)^e • ∑i,d i)=_ from hq σ]

#print axioms still_tip
#print axioms dial_kill
#print axioms dial_law
#print axioms dial_loc
#print axioms tone
#print axioms tone_at
#print axioms tone_tip
end DotsCT.Bank.FiniteRow
end