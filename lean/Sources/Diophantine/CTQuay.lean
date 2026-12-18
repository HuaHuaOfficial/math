import DotsCTCurb
import DotsCTLocalTorsion

/-! # Injectivity cost for a central boundary at any finite width

Uniform in the auxiliary tame prime and exponent, but not in the chosen
width.  Every use is after fixing that width, before varying e.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace DotsCT.Bank
open DotsCurve AstraSelmer Filter Finset
open scoped Classical
local notation "k" => ℚ_[2]
variable {K:Type} [Field K] {m ε:ℚ} {p n b e:ℕ} {t:Γ K→ℕ}

def place (m:ℚ) (F:K→+*k) : Geom (m:K) →+ Geom (m:k) :=
  pointHom (closureMap F) ((over_base F (m:K)).trans (congrArg (ι k) (map_ratCast F m)))

theorem place_injective (m:ℚ) (F:K→+*k) : Function.Injective (place m F) :=
  onPoints_injective (closureMap F) ((over_base F (m:K)).trans (congrArg (ι k) (map_ratCast F m)))

theorem place_act (F:K→+*k) (σ:Γ k) (P:Geom (m:K)) :
    place m F (act (m:K) (resGal F σ) P)=act (m:k) σ (place m F P) := by
  suffices h:∀d:k,∀h:F (m:K)=d,
      pointHom (closureMap F) ((over_base F (m:K)).trans (congrArg (ι k) h))
        (act (m:K) (resGal F σ) P)=act d σ
        (pointHom (closureMap F) ((over_base F (m:K)).trans (congrArg (ι k) h)) P) from
    h _ (map_ratCast F m)
  rintro _ rfl
  exact mapGeom_act F σ P

def locate (m:ℚ) (F:K→+*k) : Row (m:K) →+ Row (m:k) where
  toFun x σ j:=place m F (x (resGal F σ) j)
  map_zero':=by funext σ j; exact map_zero _
  map_add' _ _:=by funext σ j; exact map_add _ _ _

theorem locate_edge (F:K→+*k) (t:Γ K→ℕ) (n:ℕ) (x:ℕ→Geom (m:K)) :
    locate m F (edge (m:K) t n x)=
      edge (m:k) (t ∘ resGal F) n (fun j=>place m F (x j)) := by
  funext σ j
  change place m F (edge (m:K) t n x (resGal F σ) j)=_
  simp only [edge_apply,Pi.sub_apply,skew_apply,map_sub,map_sum,map_nsmul,place_act,Function.comp_apply]

theorem locate_wall (F:K→+*k) {x:Row (m:K)} (hx:x∈Walls (m:K) t n e) :
    locate m F x∈Walls (m:k) (t ∘ resGal F) n e := by
  obtain ⟨z,hz,he,rfl⟩:=hx
  exact ⟨fun j=>place m F (z j),fun j hj=>by change place m F (z j)=0;rw [hz _ hj,map_zero],
    fun j=>by change (2:ℕ)^e • place m F (z j)=0;rw [←map_nsmul,he,map_zero],(locate_edge F t n z).symm⟩

theorem frozen (sm:Sample p ε m) (F:K→+*k) {P:Geom (m:K)}
    (he:(2:ℕ)^e • P=0) (hf:∀σ:Γ k,act (m:K) (resGal F σ) P=P) :
    (4:ℕ) • P=0 := by
  have hh:∀σ:Γ k,act (m:k) σ (place m F P)=place m F P:=
    fun σ=>(place_act F σ P).symm.trans (congrArg _ (hf σ))
  obtain ⟨Q,hQ⟩:=(act_fixed _).mp hh
  let f:Points (m:k)→+Geom (m:k):=pointHom (ι k) rfl
  change f Q=place m F P at hQ
  have hf':Function.Injective f:=onPoints_injective (ι k) rfl
  have hq:(2:ℕ)^e • Q=0:=by
    apply hf'
    rw [map_nsmul,hQ,←map_nsmul,he,map_zero,map_zero]
  apply place_injective m F
  rw [map_nsmul,←hQ,←map_nsmul,LocalTwo.sample_torsion sm e Q hq,map_zero,map_zero]

theorem unbill (sm:Sample p ε m) (F:K→+*k)
    {x:Row (m:K)} (hx:x∈Walls (m:K) t (n+1) e)
    (hf:∀σ:Γ k,x (resGal F σ) n=0) :
    (4:ℕ) • x∈Walls (m:K) t n e := by
  obtain ⟨z,hz,he,rfl⟩:=hx
  have hk:(4:ℕ) • z n=0:= by
    apply frozen sm F (he n)
    intro σ
    exact sub_eq_zero.mp ((edge_head t hz (resGal F σ)).symm.trans (hf σ))
  let d:ℕ→Geom (m:K):=(4:ℕ) • z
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

theorem shrink_wall (sm:Sample p ε m) (F:K→+*k)
    {x:Row (m:K)} (hx:x∈Walls (m:K) t (n+b) e)
    (hf:∀σ:Γ k,∀j,n≤j→x (resGal F σ) j=0) :
    (4:ℕ)^b • x∈Walls (m:K) t n e := by
  induction b generalizing x with
  | zero => simpa using hx
  | succ b ih =>
    rw [pow_succ,mul_smul]
    have h:=unbill sm F (n:=n+b) hx (fun σ=>hf σ _ (by omega))
    apply ih h
    intro σ j hj
    change (4:ℕ) • x (resGal F σ) j=0
    rw [hf _ _ hj,smul_zero]

theorem strict_vanish (sm:Sample p ε m) (F:K→+*k)
    {x:Row (m:K)} (hx:x∈Walls (m:K) t n e)
    (hf:∀σ:Γ k,x (resGal F σ)=0) :
    (4:ℕ)^n • x=0 := by
  have h:=shrink_wall sm F (n:=0) (b:=n) (x:=x) (e:=e) (t:=t)
    (by simpa using hx) (fun σ j _=>congrFun (hf σ) j)
  obtain ⟨z,hz,_,he⟩:=h
  have eq:z=0:=funext fun j=>hz j (Nat.zero_le _)
  rw [←he,eq,map_zero]

#print axioms place_injective
#print axioms place_act
#print axioms locate_edge
#print axioms locate_wall
#print axioms frozen
#print axioms unbill
#print axioms shrink_wall
#print axioms strict_vanish

end DotsCT.Bank
end
