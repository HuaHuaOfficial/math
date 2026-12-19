import ReciprocalSums.DescentCohomology.CTRelation

/-! Cost of any extra pure-T integral row.
A single nonzero digit of a relation allows simultaneous injection of
independent information into disjoint translates of the probe table.
This is a cardinal bound on the actual strict group, not a freeness assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Scarcity
open ReciprocalSums.DescentCohomology.Dual
open scoped Classical

variable {M J : Type} [AddCommGroup M] {a b k t e : ℕ}

def pulse (a:ℕ) : Dual.Circle := ↑((1:ℚ)/(2^a:ℕ))

theorem order_pulse : addOrderOf (pulse a)=2^a := by
  let : Fact ((0:ℚ)<1) := ⟨zero_lt_one⟩
  exact AddCircle.addOrderOf_period_div (p:=(1:ℚ)) (by positivity : (0:ℕ)<2^a)

theorem packed (y:Dual.Circle) (hy:(2:ℕ)^a • y=0) :
    ∃i:Fin (2^a),i.val • pulse a=y := by
  have hp : 0<(2:ℕ)^a:=by positivity
  obtain ⟨r,hr⟩:=circle_generator hp y hy
  refine ⟨⟨r%(2^a),Nat.mod_lt _ hp⟩,?_⟩
  change (r%(2^a)) • pulse a=y
  exact (show (r%(2^a)) • pulse a=r • pulse a by
    simpa only [order_pulse] using mod_addOrderOf_nsmul (pulse a) r).trans hr

theorem scaled_order {w:ℕ} (hw:¬2^e∣w) :
    2^(a-e) ≤ addOrderOf (w • pulse a) := by
  have hw0:w≠0:=by rintro rfl; exact hw (dvd_zero _)
  rw [addOrderOf_nsmul' _ hw0,order_pulse]
  obtain ⟨i,hi,he⟩:= (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2^a) w)
  have hd:2^i∣w:=he ▸ Nat.gcd_dvd_right (2^a) w
  have hl:i<e:=lt_of_not_ge (fun h=>hw ((pow_dvd_pow 2 h).trans hd))
  rw [he,Nat.le_div_iff_mul_le (by positivity:0<(2:ℕ)^i),←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scaled_inj {w:ℕ} (hw:¬2^e∣w) (u v:Fin (2^(a-e)))
    (h:w • (u.val • pulse a)=w • (v.val • pulse a)) : u=v := by
  rw [smul_comm w u.val,smul_comm w v.val] at h
  have bound (x:Fin (2^(a-e))) : x.val < addOrderOf (w • pulse a) :=
    x.isLt.trans_le (scaled_order hw)
  apply Fin.ext
  wlog hle:u.val≤v.val generalizing u v
  · exact (this v u h.symm (by omega)).symm
  have hz:(v.val-u.val) • (w • pulse a)=0:=by
    have hh:(v.val-u.val) • (w • pulse a)+u.val • (w • pulse a)=0+u.val • (w • pulse a):=by
      rw [←add_nsmul,Nat.sub_add_cancel hle,zero_add,h]
    exact add_right_cancel hh
  have hd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  by_contra hu
  have := Nat.le_of_dvd (by omega:0<v.val-u.val) hd
  have := bound v
  omega

def mark (j₀:J) (t:ℕ) (f:Fin k→Fin (2^(a-e))) (j:J) (u:ℕ) : Dual.Circle :=
  if h:∃ i:Fin k,j=j₀ ∧ u=t+i.val*(t+1) then (f h.choose).val • pulse a else 0

theorem mark_here (j₀:J) (t:ℕ) (f:Fin k→Fin (2^(a-e))) (i:Fin k) :
    mark (a:=a) (e:=e) j₀ t f j₀ (t+i.val*(t+1))=(f i).val • pulse a := by
  have he:∃ j:Fin k,j₀=j₀ ∧ t+i.val*(t+1)=t+j.val*(t+1):=⟨i,rfl,rfl⟩
  have hi:i=he.choose:=Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _)
    (Nat.add_left_cancel he.choose_spec.2))
  rw [mark,dite_eq_left he,←hi]

theorem mark_bound (t:ℕ) (i:Fin k) (hk:k*(t+1)≤b) : t+i.val*(t+1)<b := by
  have hl:=(Nat.mul_le_mul_right (t+1) i.isLt).trans hk
  rw [Nat.succ_mul] at hl
  omega

theorem mark_zero {j₀ j:J} (f:Fin k→Fin (2^(a-e))) {u:ℕ}
    (hk:k*(t+1)≤b) (hu:b≤u) : mark (a:=a) (e:=e) j₀ t f j u=0 := by
  rw [mark,dite_eq_right]
  rintro ⟨i,_,rfl⟩
  exact (mark_bound t i hk).not_ge hu

theorem mark_agree {j₀ j:J} {f g:Fin k→Fin (2^(a-e))} {i:Fin k} {u:ℕ}
    (hg:∀m:Fin k,i < m → f m=g m) (hne:j=j₀ → u≠t) :
    mark (a:=a) (e:=e) j₀ t f j (u+i.val*(t+1))=
    mark (a:=a) (e:=e) j₀ t g j (u+i.val*(t+1)) := by
  unfold mark
  split
  next hc =>
    have hd:=hc.choose_spec.2
    have hi:i<hc.choose:=by
      by_contra h
      rcases (le_of_not_gt h).eq_or_lt with he|hl
      · rw [he] at hd; exact hne hc.choose_spec.1 (by omega)
      have hp:=Nat.mul_le_mul_right (t+1) hl
      rw [Nat.succ_mul] at hp
      omega
    rw [hg _ hi]
  rfl

variable (T:Module.End ℤ M) (l:J→Dual.Char M)

def tagged (b a e t:ℕ) (j₀:J) (z:M × (Fin k→Fin (2^(a-e)))) (q:J×Fin b) : Dual.Circle :=
  probes T l b z.1 q + mark (a:=a) (e:=e) j₀ t z.2 q.1 q.2.val

theorem tagged_torsion (j₀:J) (h2:∀x:M,(2:ℕ)^a • x=0)
    (z:M × (Fin k→Fin (2^(a-e)))) (q:J × Fin b) :
    (2:ℕ)^a • tagged T l b a e t j₀ z q=0 := by
  have hz:(2:ℕ)^a • probes T l b z.1 q=0:=
    congrFun ((map_nsmul (probes T l b) _ _).symm.trans
      ((congrArg (probes T l b) (h2 z.1)).trans (map_zero _))) q
  have hp:(2:ℕ)^a • pulse a=0:=by simpa only [order_pulse] using addOrderOf_nsmul_eq_zero (pulse a)
  rw [tagged,smul_add,hz,zero_add,mark]
  split
  · rw [smul_comm,hp,smul_zero]
  exact smul_zero _

variable [Fintype J]

theorem tagged_injective (hf:Function.Injective (probes T l b)) (ht:T^b=0)
    (w:J→ℕ→ℕ) (hrel:∀x:M,∑j,∑u∈Finset.range b,w j u • l j ((T^u) x)=0)
    {j₀:J} (hw:¬2^e∣w j₀ t) (hk:k*(t+1)≤b) :
    Function.Injective (tagged (k:=k) T l b a e t j₀) := by
  rintro ⟨x,f⟩ ⟨y,g⟩ he
  have hb (j:J) (u:ℕ) : l j ((T^u) (x-y)) =
      mark (a:=a) (e:=e) j₀ t g j u - mark (a:=a) (e:=e) j₀ t f j u := by
    by_cases hu:u<b
    · have h:=congrFun he (j,⟨u,hu⟩)
      change l j ((T^u) x)+mark (a:=a) (e:=e) j₀ t f j u=
        l j ((T^u) y)+mark (a:=a) (e:=e) j₀ t g j u at h
      rw [map_sub,map_sub,sub_eq_sub_iff_add_eq_add]
      exact h.trans (add_comm _ _)
    have hz:T^u=0:=by
      rw [←Nat.sub_add_cancel (le_of_not_gt hu),pow_add,ht,mul_zero]
    rw [hz,mark_zero g hk (le_of_not_gt hu),mark_zero f hk (le_of_not_gt hu),sub_self]
    exact map_zero _
  have hfg:f=g:=by
    by_contra hn
    let S:=Finset.univ.filter (fun i=>f i≠g i)
    have hs:S.Nonempty:=by
      obtain ⟨i,hi⟩:=Function.ne_iff.mp hn
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let i:=S.max' hs
    have hi:f i≠g i:=(Finset.mem_filter.mp (S.max'_mem hs)).2
    have hg:∀m:Fin k,i < m → f m=g m:=by
      intro m hm
      by_contra h
      exact hm.not_ge (Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hsub:=hrel ((T^(i.val*(t+1))) (x-y))
    simp only [←mul_apply_eq_comp,←pow_add,hb] at hsub
    rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)] at hsub
    · rw [Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr (by
        have := mark_bound t i hk; omega))] at hsub
      · rw [mark_here,mark_here,smul_sub,sub_eq_zero] at hsub
        exact hi (scaled_inj hw (f i) (g i) hsub.symm)
      intro u _ hu
      rw [mark_agree (a:=a) (e:=e) hg (u:=u) (j:=j₀) (j₀:=j₀) (fun _=>hu),sub_self,smul_zero]
    intro j _ hj
    apply Finset.sum_eq_zero
    intro u _
    rw [mark_agree (a:=a) (e:=e) hg (u:=u) (j:=j) (j₀:=j₀)
      (fun eq=>False.elim (hj eq)),sub_self,smul_zero]
  subst g
  have hxy:x=y:=by
    apply hf
    funext q
    exact add_right_cancel (congrFun he q)
  rw [hxy]

theorem price (h2:∀x:M,(2:ℕ)^a • x=0) (ht:T^b=0)
    (hf:Function.Injective (probes T l b)) (w:J→ℕ→ℕ)
    (hrel:∀x:M,∑j,∑u∈Finset.range b,w j u • l j ((T^u) x)=0)
    {j₀:J} (hw:¬2^e∣w j₀ t) (hk:k*(t+1)≤b) :
    Nat.card M * (2^(a-e))^k ≤ (2^a)^(Fintype.card J*b) := by
  choose d hd using fun z:M × (Fin k→Fin (2^(a-e)))=>fun q:J × Fin b=>
    packed _ (tagged_torsion (t:=t) (e:=e) T l j₀ h2 z q)
  have hi:Function.Injective d:=by
    intro z y h
    apply tagged_injective (a:=a) T l hf ht w hrel hw hk
    funext q
    rw [←hd z q,←hd y q,h]
  let z : Fin k→Fin (2^(a-e)) := fun _=>⟨0,by positivity⟩
  let : Fintype M := Fintype.ofInjective (fun x=>d (x,z)) (fun _ _ h=>congrArg Prod.fst (hi h))
  have hh:=Fintype.card_le_of_injective d hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    using hh

end ReciprocalSums.DescentCohomology.Scarcity
end
