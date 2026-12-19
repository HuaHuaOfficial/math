import ReciprocalSums.PrimeSelection.CrossPWall
import ReciprocalSums.DescentConditions.CrossDGlide
import ReciprocalSums.DescentConditions.CrossDEdge
import ReciprocalSums.DescentConditions.CrossDActual
import ReciprocalSums.DescentCohomology.CTQuay

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω ι closureMap resGal over_act over_base)
open Artin (act)
open Finset WeierstrassCurve
open ReciprocalSums.CrossDyad
open scoped Classical
local notation "k" => ℚ_[2]
variable {K:Type} [Field K] {α β:ℚ} {n b e:ℕ} {t:Γ K→ℕ}

def convertAt (α β:ℚ) (F:K→+*k) : Geom (α:K) (β:K) →+ Geom (α:k) (β:k) :=
  G5.CTSk.pointHom (closureMap F) (model_map _ ((over_base F (α:K)).trans
    (congrArg (ι k) (map_ratCast F α))) ((over_base F (β:K)).trans
    (congrArg (ι k) (map_ratCast F β))))

theorem convertAt_apply (α β:ℚ) (F:K→+*k) (P:Geom (α:K) (β:K)) :
    convertAt α β F P =
  G5.CTSk.onPoints (closureMap F) (model_map _ ((over_base F (α:K)).trans
    (congrArg (ι k) (map_ratCast F α))) ((over_base F (β:K)).trans
    (congrArg (ι k) (map_ratCast F β)))) P := rfl

def place (sm:Packet α β) (F:K→+*k) :
    Geom (α:K) (β:K) →+ ReciprocalSums.Selmer.Geom ((β/α:ℚ):k) :=
  (Disk.overA sm.disk β).symm.toAddMonoidHom.comp (convertAt α β F)

variable (sm:Packet α β)
theorem place_injective (F:K→+*k) : Function.Injective (place sm F) := by
  change Function.Injective ((Disk.overA sm.disk β).symm ∘ convertAt α β F)
  apply (Disk.overA sm.disk β).symm.injective.comp
  rintro (_|⟨x,y,hx⟩) (_|⟨u,v,hu⟩) e
  · rfl
  · cases e
  · cases e
  simp only [convertAt_apply] at e
  erw [G5.CTSk.onPoints_some,G5.CTSk.onPoints_some,Affine.Point.some.injEq] at e
  rw [Affine.Point.some.injEq]
  exact ⟨(closureMap F).injective e.1,(closureMap F).injective e.2⟩

theorem place_act (F:K→+*k) (σ:Γ k) (P:Geom (α:K) (β:K)) :
    place sm F (act (α:K) (β:K) (resGal F σ) P)=
      ReciprocalSums.Selmer.act ((β/α:ℚ):k) σ (place sm F P) := by
  apply (Disk.overA sm.disk β).injective
  rw [←Disk.act_turn]
  simp only [place, AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]
  cases P with
  | zero => rfl
  | some x y hp =>
    simp only [convertAt_apply]
    unfold act
    erw [G5.CTSk.act_some,G5.CTSk.onPoints_some,G5.CTSk.onPoints_some,
      G5.CTSk.act_some,Affine.Point.some.injEq]
    exact ⟨over_act F σ x,over_act F σ y⟩

def locate (sm:Packet α β) (F:K→+*k) : Row (α:K) (β:K) →+ ReciprocalSums.DescentCohomology.Bank.Row ((β/α:ℚ):k) where
  toFun x σ j:=place sm F (x (resGal F σ) j)
  map_zero':=by funext σ j; exact map_zero _
  map_add' _ _:=by funext σ j; exact map_add _ _ _

theorem locate_edge (F:K→+*k) (t:Γ K→ℕ) (n:ℕ) (x:ℕ→Geom (α:K) (β:K)) :
    locate sm F (edge (α:K) (β:K) t n x)=
      ReciprocalSums.DescentCohomology.Bank.edge ((β/α:ℚ):k) (t ∘ resGal F) n (fun j=>place sm F (x j)) := by
  funext σ j
  change place sm F (edge (α:K) (β:K) t n x (resGal F σ) j)=_
  simp only [ReciprocalSums.DescentCohomology.Bank.edge_apply,ReciprocalSums.DescentCohomology.Bank.skew_apply,edge_apply,Pi.sub_apply,skew_apply,map_sub,map_sum,map_nsmul,place_act,Function.comp_apply]

theorem locate_wall (F:K→+*k) {x:Row (α:K) (β:K)} (hx:x∈Walls (α:K) (β:K) t n e) :
    locate sm F x∈ReciprocalSums.DescentCohomology.Bank.Walls ((β/α:ℚ):k) (t ∘ resGal F) n e := by
  obtain ⟨z,hz,he,rfl⟩:=hx
  exact ⟨fun j=>place sm F (z j),fun j hj=>by change place sm F (z j)=0;rw [hz _ hj,map_zero],
    fun j=>by change (2:ℕ)^e • place sm F (z j)=0;rw [←map_nsmul,he,map_zero],(locate_edge sm F t n z).symm⟩


theorem frozen (sm:Packet α β) (F:K→+*k) {P:Geom (α:K) (β:K)}
    (he:(2:ℕ)^e • P=0) (hf:∀σ:Γ k,act (α:K) (β:K) (resGal F σ) P=P) :
    (4:ℕ) • P=0 := by
  have hh:∀σ:Γ k,ReciprocalSums.Selmer.act ((β/α:ℚ):k) σ (place sm F P)=place sm F P:=
    fun σ=>(place_act sm F σ P).symm.trans (congrArg _ (hf σ))
  obtain ⟨Q,hQ⟩:=(ReciprocalSums.Selmer.act_fixed _).mp hh
  let f:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):k)→+ReciprocalSums.Selmer.Geom ((β/α:ℚ):k):=ReciprocalSums.Selmer.pointHom (ι k) rfl
  change f Q=place sm F P at hQ
  have hf':Function.Injective f:=ReciprocalSums.Selmer.onPoints_injective (ι k) rfl
  have hq:(2:ℕ)^e • Q=0:=by
    apply hf'
    rw [map_nsmul,hQ,←map_nsmul,he,map_zero,map_zero]
  have hs:Stiff ((β/α:ℚ):k) := by rw [Rat.cast_div]; exact sm.stiff
  apply place_injective sm F
  rw [map_nsmul,←hQ,←map_nsmul,hs.bound e Q hq,map_zero,map_zero]

theorem unbill (sm:Packet α β) (F:K→+*k)
    {x:Row (α:K) (β:K)} (hx:x∈Walls (α:K) (β:K) t (n+1) e)
    (hf:∀σ:Γ k,x (resGal F σ) n=0) :
    (4:ℕ) • x∈Walls (α:K) (β:K) t n e := by
  obtain ⟨z,hz,he,rfl⟩:=hx
  have hk:(4:ℕ) • z n=0:= by
    apply frozen sm F (he n)
    intro σ
    exact sub_eq_zero.mp ((edge_head t hz (resGal F σ)).symm.trans (hf σ))
  let d:ℕ→Geom (α:K) (β:K):=(4:ℕ) • z
  have hd (j:ℕ) (hj:n≤j) : d j=0:=by
    rcases hj.eq_or_lt with rfl|h
    · exact hk
    change (4:ℕ) • z j=0
    rw [hz _ h,smul_zero]
  refine ⟨d,hd,fun j=>?_,?_⟩
  · change (2:ℕ)^e • ((4:ℕ) • z j)=0
    rw [smul_comm,he,smul_zero]
  rw [edge_raise t hd (Nat.le_succ n)]
  exact map_nsmul _ _ _

theorem shrink_wall (sm:Packet α β) (F:K→+*k)
    {x:Row (α:K) (β:K)} (hx:x∈Walls (α:K) (β:K) t (n+b) e)
    (hf:∀σ:Γ k,∀j,n≤j→x (resGal F σ) j=0) :
    (4:ℕ)^b • x∈Walls (α:K) (β:K) t n e := by
  induction b generalizing x with
  | zero => simpa using hx
  | succ b ih =>
    rw [pow_succ,mul_smul]
    have h:=unbill sm F (n:=n+b) hx (fun σ=>hf σ _ (by omega))
    apply ih h
    intro σ j hj
    change (4:ℕ) • x (resGal F σ) j=0
    rw [hf _ _ hj,smul_zero]

theorem strict_vanish (sm:Packet α β) (F:K→+*k)
    {x:Row (α:K) (β:K)} (hx:x∈Walls (α:K) (β:K) t n e)
    (hf:∀σ:Γ k,x (resGal F σ)=0) :
    (4:ℕ)^n • x=0 := by
  have h:=shrink_wall sm F (n:=0) (b:=n) (x:=x) (e:=e) (t:=t)
    (by simpa using hx) (fun σ j _=>congrFun (hf σ) j)
  obtain ⟨z,hz,_,he⟩:=h
  have eq:z=0:=funext fun j=>hz j (Nat.zero_le _)
  rw [←he,eq,map_zero]


end ReciprocalSums.CrossPrime.Triad.Bank
end
