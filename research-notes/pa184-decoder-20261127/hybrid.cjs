const fs=require("fs"),path=require("path");
const base=path.join(__dirname,"../../machines/pa184");
const file=p=>fs.readFileSync(path.join(base,p),"utf8");
let source=file("verify.cjs").split("const auditPA184 = ")[1].split("\n};\n")[0]+"\n}";
const needle="  return {table:dense.flat()";
const ext=fs.readFileSync(path.join(__dirname,"hybrid-body.js"),"utf8");
if(!source.includes(needle)) throw Error("checker marker");
const fn=eval("("+source.replace(needle,ext+"\n"+needle)+")");
fn(file("inputs/zf192.tm"),JSON.parse(file("inputs/source.json")),file("inputs/Program.lean"))

