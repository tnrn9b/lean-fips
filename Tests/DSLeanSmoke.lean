import DSLean

external smoke where
  "yes" <==> True
  "no"  <==> False

#check fromExternal smoke "yes"
#check toExternal smoke «False»
