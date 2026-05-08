import javax.swing.*;// interfaz grafica
import javax.swing.border.*;// borde para los componentes
import java.awt.*;// graficos
import java.awt.event.*;//botones 
import java.awt.geom.*;//formas
import java.util.*;//estructura de datos
import java.util.List;// lista
import java.util.stream.Collectors;// operaciones

public class GrafoSincelejoV extends JFrame {

    // ===================== MODELOS =====================
    static class Nodo { // creacion de  nodos
        String id, nombre, tipo;
        double lat, lon;
        int px, py;// cocrdenadas

        Nodo(String id, String nombre, String tipo, double lat, double lon) {
            this.id = id; this.nombre = nombre; this.tipo = tipo;
            this.lat = lat; this.lon = lon;
        }

        Color getColor() {// clasificacion de nodos
            switch (tipo) {
                case "uni":   return new Color(59, 130, 246);
                case "salud": return new Color(16, 185, 129);
                case "mov":   return new Color(245, 158, 11);
                case "com":   return new Color(236, 72, 153);
                default:      return new Color(139, 92, 246);
            }
        }
    }

    static class Arista {
        String desde, hasta;
        double peso;
        Arista(String d, String h, double p) { desde=d; hasta=h; peso=p; }
    }

    // ===================== creacion del arbol AVL =====================
    static class AVLNode {
        String key, value;
        int height;
        AVLNode left, right;
        AVLNode(String k, String v) { key=k; value=v; height=1; }
    }

    static class AVLTree {
        AVLNode root;

        int h(AVLNode n) { return n==null?0:n.height; }
        int bal(AVLNode n) { return n==null?0:h(n.left)-h(n.right); }

        AVLNode rr(AVLNode y) {
            AVLNode x=y.left; y.left=x.right; x.right=y;
            y.height=Math.max(h(y.left),h(y.right))+1;
            x.height=Math.max(h(x.left),h(x.right))+1;
            return x;
        }
        AVLNode rl(AVLNode x) {
            AVLNode y=x.right; x.right=y.left; y.left=x;
            x.height=Math.max(h(x.left),h(x.right))+1;
            y.height=Math.max(h(y.left),h(y.right))+1;
            return y;
        }

        AVLNode ins(AVLNode n, String k, String v) {
            if(n==null) return new AVLNode(k,v);
            int c=k.compareTo(n.key);
            if(c<0) n.left=ins(n.left,k,v);
            else if(c>0) n.right=ins(n.right,k,v);
            else { n.value=v; return n; }
            n.height=Math.max(h(n.left),h(n.right))+1;
            int b=bal(n);
            if(b>1&&k.compareTo(n.left.key)<0) return rr(n);
            if(b<-1&&k.compareTo(n.right.key)>0) return rl(n);
            if(b>1&&k.compareTo(n.left.key)>0){n.left=rl(n.left);return rr(n);}
            if(b<-1&&k.compareTo(n.right.key)<0){n.right=rr(n.right);return rl(n);}
            return n;
        }

        void insert(String k, String v) { root=ins(root,k,v); }

        AVLNode del(AVLNode n, String k) {
            if(n==null) return null;
            int c=k.compareTo(n.key);
            if(c<0) n.left=del(n.left,k);
            else if(c>0) n.right=del(n.right,k);
            else {
                if(n.left==null) return n.right;
                if(n.right==null) return n.left;
                AVLNode mn=n.right;
                while(mn.left!=null) mn=mn.left;
                n.key=mn.key; n.value=mn.value;
                n.right=del(n.right,mn.key);
            }
            n.height=Math.max(h(n.left),h(n.right))+1;
            int b=bal(n);
            if(b>1&&bal(n.left)>=0) return rr(n);
            if(b>1&&bal(n.left)<0){n.left=rl(n.left);return rr(n);}
            if(b<-1&&bal(n.right)<=0) return rl(n);
            if(b<-1&&bal(n.right)>0){n.right=rr(n.right);return rl(n);}
            return n;
        }

        void delete(String k) { root=del(root,k); }
    }

    // ===================== ESTADO =====================
    Map<String,Nodo> nodos = new LinkedHashMap<>();
    List<Arista> aristas   = new ArrayList<>();
    AVLTree avl            = new AVLTree();

    // Fuente y sumidero fijos para el flujo maximo
    final String FUENTE   = "N00";
    final String SUMIDERO = "N06";

    // Resultado dinamico del flujo maximo (calculado por Edmonds-Karp)
    int    flujoMaximoValor = 0;
    List<String[]> flujoAristasActivas = new ArrayList<>(); // pares [desde,hasta] que llevan flujo

    // ===================== EDMONDS-KARP (Ford-Fulkerson con BFS) =====================
    void recalcularFlujoMaximo() {
        // Solo operar sobre nodos presentes
        List<String> ids = new ArrayList<>(nodos.keySet());
        if (!ids.contains(FUENTE) || !ids.contains(SUMIDERO)) {
            flujoMaximoValor = 0;
            flujoAristasActivas.clear();
            return;
        }

        // Construir mapa de capacidades residuales
        Map<String, Map<String, Integer>> cap = new HashMap<>();
        for (String id : ids) cap.put(id, new HashMap<>());
        for (Arista a : aristas) {
            if (!nodos.containsKey(a.desde) || !nodos.containsKey(a.hasta)) continue;
            int w = (int) a.peso;
            cap.get(a.desde).merge(a.hasta, w, Integer::sum);
        }

        // Flujo enviado por cada arista (para dibujar)
        Map<String, Map<String, Integer>> flow = new HashMap<>();
        for (String id : ids) { flow.put(id, new HashMap<>()); }

        int totalFlow = 0;

        while (true) {
            // BFS para encontrar camino aumentante
            Map<String, String> parent = new HashMap<>();
            Queue<String> queue = new LinkedList<>();
            queue.add(FUENTE);
            parent.put(FUENTE, FUENTE);
            while (!queue.isEmpty() && !parent.containsKey(SUMIDERO)) {
                String u = queue.poll();
                for (Map.Entry<String, Integer> e : cap.get(u).entrySet()) {
                    String v = e.getKey();
                    int residual = e.getValue() - flow.getOrDefault(u, new HashMap<>()).getOrDefault(v, 0);
                    if (residual > 0 && !parent.containsKey(v)) {
                        parent.put(v, u);
                        queue.add(v);
                    }
                }
            }
            if (!parent.containsKey(SUMIDERO)) break;

            // Encontrar capacidad minima en el camino
            int pathFlow = Integer.MAX_VALUE;
            String v = SUMIDERO;
            while (!v.equals(FUENTE)) {
                String u = parent.get(v);
                int residual = cap.get(u).get(v) - flow.getOrDefault(u, new HashMap<>()).getOrDefault(v, 0);
                pathFlow = Math.min(pathFlow, residual);
                v = u;
            }

            // Actualizar flujos en el camino
            v = SUMIDERO;
            while (!v.equals(FUENTE)) {
                String u = parent.get(v);
                flow.computeIfAbsent(u, k -> new HashMap<>()).merge(v,  pathFlow, Integer::sum);
                flow.computeIfAbsent(v, k -> new HashMap<>()).merge(u, -pathFlow, Integer::sum);
                v = u;
            }
            totalFlow += pathFlow;
        }

        flujoMaximoValor = totalFlow;

        // Recopilar aristas que transportan flujo positivo (para dibujarlas)
        flujoAristasActivas.clear();
        for (Map.Entry<String, Map<String, Integer>> e : flow.entrySet()) {
            String desde = e.getKey();
            for (Map.Entry<String, Integer> f : e.getValue().entrySet()) {
                if (f.getValue() > 0) {
                    flujoAristasActivas.add(new String[]{desde, f.getKey(), String.valueOf(f.getValue())});
                }
            }
        }
    }

    void inicializar() {
        agregar("N00","UAJS/CORPOSUCRE", "uni",  9.2996,-75.3925);
        agregar("N01","UAJS Sede C",     "uni",  9.2958,-75.3922);
        agregar("N02","UNISUCRE",        "uni",  9.3110,-75.3810);
        agregar("N03","CECAR",           "uni",  9.3088,-75.3679);
        agregar("N04","IPS SEYSA",       "salud",9.2972,-75.3952);
        agregar("N05","Clinica Americas","salud",9.3017,-75.4034);
        agregar("N06","Terminal",        "mov",  9.2956,-75.3833);
        agregar("N07","Mercado Papayo",  "com",  9.2946,-75.3866);
        agregar("N08","Av. Alfonso Lopez","mov", 9.2920,-75.3955);
        agregar("N09","Parque Santander","ref",  9.3029,-75.3945);
        agregar("N10","Calle30/Troncal", "mov",  9.3088,-75.3679);
        agregar("N11","Barrio Puerta Roja","ref",9.2991,-75.3860);

        conectar("N00","N01", 3); conectar("N00","N05",10); conectar("N00","N08", 8);
        conectar("N01","N04", 4); conectar("N01","N08", 6); conectar("N01","N10",15);
        conectar("N02","N05",12); conectar("N02","N09", 9); conectar("N02","N11", 7);
        conectar("N03","N10", 2); conectar("N03","N06",18);
        conectar("N04","N07", 5); conectar("N04","N09", 6);
        conectar("N05","N09", 8);
        conectar("N06","N09",10); conectar("N06","N07", 4);
        conectar("N07","N09", 5);
        conectar("N08","N10",20);
        conectar("N10","N06",16);
        conectar("N10","N11", 8);
        conectar("N11","N06", 6);
        conectar("N09","N06",10);

        for(Nodo n:nodos.values()) avl.insert(n.id,n.nombre);
    }

    void agregar(String id,String nombre,String tipo,double lat,double lon){
        nodos.put(id,new Nodo(id,nombre,tipo,lat,lon));
    }
    void conectar(String a,String b,double p){
        aristas.add(new Arista(a,b,p));
        aristas.add(new Arista(b,a,p));
    }

    // ===================== DIJKSTRA =====================
    List<String> getCamino(String origen, String destino){
        Map<String,Double> dist=new HashMap<>();
        Map<String,String> prev=new HashMap<>();
        PriorityQueue<String> pq=new PriorityQueue<>(Comparator.comparingDouble(dist::get));
        for(String id:nodos.keySet()) dist.put(id,Double.MAX_VALUE);
        dist.put(origen,0.0); pq.add(origen);
        while(!pq.isEmpty()){
            String u=pq.poll();
            for(Arista a:aristas){
                if(!a.desde.equals(u)||!nodos.containsKey(a.hasta)) continue;
                double nd=dist.get(u)+a.peso;
                if(nd<dist.getOrDefault(a.hasta,Double.MAX_VALUE)){
                    dist.put(a.hasta,nd); prev.put(a.hasta,u);
                    pq.remove(a.hasta); pq.add(a.hasta);
                }
            }
        }
        List<String> path=new ArrayList<>();
        String cur=destino;
        while(cur!=null){path.add(0,cur);cur=prev.get(cur);}
        if(path.isEmpty()||!path.get(0).equals(origen)) return new ArrayList<>();
        return path;
    }

    double getTiempo(String origen,String destino){
        Map<String,Double> dist=new HashMap<>();
        PriorityQueue<String> pq=new PriorityQueue<>(Comparator.comparingDouble(dist::get));
        for(String id:nodos.keySet()) dist.put(id,Double.MAX_VALUE);
        dist.put(origen,0.0); pq.add(origen);
        while(!pq.isEmpty()){
            String u=pq.poll();
            for(Arista a:aristas){
                if(!a.desde.equals(u)||!nodos.containsKey(a.hasta)) continue;
                double nd=dist.get(u)+a.peso;
                if(nd<dist.getOrDefault(a.hasta,Double.MAX_VALUE)){
                    dist.put(a.hasta,nd); pq.remove(a.hasta); pq.add(a.hasta);
                }
            }
        }
        return dist.getOrDefault(destino,Double.MAX_VALUE);
    }


    // ===================== HAVERSINE (distancia real en km) =====================
    double haversine(double lat1,double lon1,double lat2,double lon2){
        final double R=6371.0;
        double dLat=Math.toRadians(lat2-lat1);
        double dLon=Math.toRadians(lon2-lon1);
        double a=Math.sin(dLat/2)*Math.sin(dLat/2)+
                 Math.cos(Math.toRadians(lat1))*Math.cos(Math.toRadians(lat2))*
                 Math.sin(dLon/2)*Math.sin(dLon/2);
        return R*2*Math.atan2(Math.sqrt(a),Math.sqrt(1-a));
    }

    double distanciaTotal(List<String> camino){
        double total=0;
        for(int i=0;i<camino.size()-1;i++){
            Nodo a=nodos.get(camino.get(i));
            Nodo b=nodos.get(camino.get(i+1));
            if(a!=null&&b!=null) total+=haversine(a.lat,a.lon,b.lat,b.lon);
        }
        return total;
    }

    // ===================== FLUJO MÁXIMO DINÁMICO =====================
    List<String> calcularFlujo(){
        recalcularFlujoMaximo();
        // Retorna nodos que participan en el flujo calculado
        Set<String> enFlujo = new LinkedHashSet<>();
        for (String[] par : flujoAristasActivas) {
            enFlujo.add(par[0]);
            enFlujo.add(par[1]);
        }
        return new ArrayList<>(enFlujo);
    }

    // ===================== UI =====================
    MapPanel mapPanel;
    JComboBox<String> cbOrigen,cbDestino,cbEliminar;
    JTextArea txtResultado;
    List<String> caminoActual = new ArrayList<>();
    List<String> flujoActual  = new ArrayList<>();
    boolean mostrarFlujo=false;
    boolean soloFlujo=false;
    AVLFrame avlFrame=null;

    GrafoSincelejoV(){
        inicializar();
        setTitle("Grafo Sincelejo");
        setDefaultCloseOperation(EXIT_ON_CLOSE);
        setLayout(new BorderLayout());

        mapPanel=new MapPanel();
        mapPanel.setPreferredSize(new Dimension(950,620));
        add(mapPanel,BorderLayout.CENTER);

        // Panel derecho oscuro
        JPanel right=new JPanel();
        right.setLayout(new BoxLayout(right,BoxLayout.Y_AXIS));
        right.setBackground(new Color(15,23,42));
        right.setBorder(new EmptyBorder(12,12,12,12));
        right.setPreferredSize(new Dimension(270,620));

        // Leyenda
        right.add(titulo("TIPO DE NODO"));
        right.add(leg("● Universidad",    new Color(59,130,246)));
        right.add(leg("● IPS / Salud",    new Color(16,185,129)));
        right.add(leg("● Movilidad",      new Color(245,158,11)));
        right.add(leg("● Comercio",       new Color(236,72,153)));
        right.add(leg("● Referencia",     new Color(139,92,246)));
        right.add(sep());
        right.add(titulo("ARISTAS"));
        right.add(leg("— Ruta flujo maximo", new Color(0,188,212)));
        right.add(leg("— Conexion normal",   new Color(255,77,109)));
        right.add(sep());

        // Ruta más corta
        right.add(titulo("TIEMPO ENTRE NODOS"));
        String[] ids=nodos.keySet().toArray(new String[0]);
        cbOrigen =new JComboBox<>(ids); styleC(cbOrigen);
        cbDestino=new JComboBox<>(ids); styleC(cbDestino);
        cbDestino.setSelectedIndex(Math.min(3,ids.length-1));
        right.add(cbOrigen); right.add(vgap(4)); right.add(cbDestino); right.add(vgap(6));
        JButton btnRuta=btn(" Ver ruta mas corta",new Color(59,130,246));
        btnRuta.addActionListener(e->calcularRuta());
        right.add(btnRuta); right.add(sep());

        // Flujo máximo
        JButton btnFlujo=btn(" Ver flujo maximo",new Color(0,150,180));
        btnFlujo.addActionListener(e->verFlujo());
        right.add(btnFlujo); right.add(vgap(4));


        JButton btnSoloFlujo=btn(" Solo recorrido flujo",new Color(0,100,140));
        btnSoloFlujo.addActionListener(e->verSoloFlujo());
        right.add(btnSoloFlujo); right.add(vgap(6));

        // AVL
        JButton btnAVL=btn(" Ver arbol AVL",new Color(245,158,11));
        btnAVL.addActionListener(e->verAVL());
        right.add(btnAVL); right.add(sep());

        // Eliminar nodo
        right.add(titulo("ELIMINAR NODO"));
        cbEliminar=new JComboBox<>(ids); styleC(cbEliminar);
        right.add(cbEliminar); right.add(vgap(4));
        JButton btnElim=btn(" Eliminar nodo",new Color(220,38,38));
        btnElim.addActionListener(e->{
            String sel=(String)cbEliminar.getSelectedItem();
            if(sel!=null) eliminarNodo(sel);
        });
        right.add(btnElim); right.add(sep());

        // Limpiar
        JButton btnLimpiar=btn("Limpiar seleccion",new Color(71,85,105));
        btnLimpiar.addActionListener(e->{
            caminoActual.clear(); flujoActual.clear(); mostrarFlujo=false; soloFlujo=false;
            txtResultado.setText("Seleccion limpiada.");
            mapPanel.repaint();
        });
        right.add(btnLimpiar); right.add(vgap(8));

        // Resultado
        right.add(titulo("RESULTADO"));
        txtResultado=new JTextArea(7,20);
        txtResultado.setEditable(false);
        txtResultado.setFont(new Font("Monospaced",Font.PLAIN,11));
        txtResultado.setBackground(new Color(30,41,59));
        txtResultado.setForeground(Color.WHITE);
        txtResultado.setLineWrap(true); txtResultado.setWrapStyleWord(true);
        JScrollPane sp=new JScrollPane(txtResultado);
        sp.setBorder(BorderFactory.createLineBorder(new Color(96,165,250)));
        sp.setAlignmentX(Component.LEFT_ALIGNMENT);
        sp.setMaximumSize(new Dimension(246,160));
        right.add(sp);

        add(right,BorderLayout.EAST);
        pack(); setLocationRelativeTo(null); setVisible(true);
    }

    void calcularRuta(){
        String origen=(String)cbOrigen.getSelectedItem();
        String destino=(String)cbDestino.getSelectedItem();
        if(origen.equals(destino)){txtResultado.setText("Mismo nodo.");return;}
        caminoActual=getCamino(origen,destino);
        flujoActual.clear(); mostrarFlujo=false;
        if(caminoActual.isEmpty()){
            txtResultado.setText("Sin ruta entre "+origen+" y "+destino);
        } else {
            double t=getTiempo(origen,destino);
            StringBuilder sb=new StringBuilder("Ruta mas corta:\n");
            for(int i=0;i<caminoActual.size();i++){
                String id=caminoActual.get(i);
                if(nodos.containsKey(id))
                    sb.append(id).append(": ").append(nodos.get(id).nombre);
                if(i<caminoActual.size()-1) sb.append("\n → ");
            }
            double km=distanciaTotal(caminoActual);
            sb.append(String.format("\n\n⏱ Tiempo: %d min\n📏 Distancia: %.2f km",(int)t,km));
            txtResultado.setText(sb.toString());
        }
        mapPanel.repaint();
    }

    void verFlujo(){
        caminoActual.clear();
        flujoActual=calcularFlujo();
        mostrarFlujo=true;
        soloFlujo=false;
        StringBuilder sb=new StringBuilder();
        if(!nodos.containsKey(FUENTE)||!nodos.containsKey(SUMIDERO)){
            sb.append("⚠ Fuente ("+FUENTE+") o Sumidero ("+SUMIDERO+") eliminados.\nFlujo maximo: 0");
        } else {
            sb.append(" Flujo maximo: ").append(flujoMaximoValor).append(" unidades\n");
            sb.append("Fuente: ").append(FUENTE).append(" → Sumidero: ").append(SUMIDERO).append("\n\n");
            sb.append("Aristas con flujo:\n");
            for(String[] par : flujoAristasActivas){
                String dN = nodos.containsKey(par[0])?nodos.get(par[0]).nombre:par[0];
                String hN = nodos.containsKey(par[1])?nodos.get(par[1]).nombre:par[1];
                sb.append(par[0]).append("→").append(par[1])
                  .append(" [").append(par[2]).append("]\n");
            }
        }
        txtResultado.setText(sb.toString());
        mapPanel.repaint();
    }

    void verSoloFlujo(){
        caminoActual.clear();
        flujoActual=calcularFlujo();
        mostrarFlujo=true;
        soloFlujo=true;
        StringBuilder sb=new StringBuilder();
        if(!nodos.containsKey(FUENTE)||!nodos.containsKey(SUMIDERO)){
            sb.append("⚠ Fuente o Sumidero eliminados.\nFlujo maximo: 0");
        } else {
            sb.append(" SOLO FLUJO MAXIMO\n");
            sb.append("Valor: ").append(flujoMaximoValor).append(" unidades\n\n");
            sb.append("Nodos activos:\n");
            for(String id : flujoActual){
                if(nodos.containsKey(id))
                    sb.append("• ").append(id).append(": ").append(nodos.get(id).nombre).append("\n");
            }
        }
        txtResultado.setText(sb.toString());
        mapPanel.repaint();
    }

    void verAVL(){
        if(avlFrame!=null){avlFrame.dispose();}
        avlFrame=new AVLFrame(avl.root);
        avlFrame.setVisible(true);
    }

    void eliminarNodo(String id){
        int c=JOptionPane.showConfirmDialog(this,
            "Eliminar "+id+" ("+nodos.get(id).nombre+")?",
            "Confirmar",JOptionPane.YES_NO_OPTION);
        if(c!=JOptionPane.YES_OPTION) return;

        nodos.remove(id);
        aristas.removeIf(a->a.desde.equals(id)||a.hasta.equals(id));
        avl.delete(id);

        // Actualizar combos
        cbOrigen.removeItem(id);
        cbDestino.removeItem(id);
        cbEliminar.removeItem(id);

        // Limpiar y recalcular flujo si estaba activo
        caminoActual.clear();
        if(mostrarFlujo){
            flujoActual=calcularFlujo();
            StringBuilder sb=new StringBuilder("🗑 Nodo "+id+" eliminado.\n\n");
            if(!nodos.containsKey(FUENTE)||!nodos.containsKey(SUMIDERO)){
                sb.append("⚠ Fuente o Sumidero eliminados.\nFlujo maximo: 0");
            } else {
                sb.append("🌊 Flujo recalculado: ").append(flujoMaximoValor).append(" unidades\n\n");
                sb.append("Aristas activas:\n");
                for(String[] par : flujoAristasActivas){
                    sb.append(par[0]).append("→").append(par[1])
                      .append(" [").append(par[2]).append("]\n");
                }
            }
            txtResultado.setText(sb.toString());
        } else {
            txtResultado.setText("Nodo "+id+" eliminado.\nEl grafo se actualizo.");
        }

        // Actualizar árbol AVL si está abierto
        if(avlFrame!=null&&avlFrame.isVisible()){
            avlFrame.dispose();
            avlFrame=new AVLFrame(avl.root);
            avlFrame.setVisible(true);
        }

        mapPanel.repaint();
    }

    // ===================== HELPERS =====================
    JLabel titulo(String t){
        JLabel l=new JLabel(t);
        l.setForeground(new Color(147,197,253));
        l.setFont(new Font("Arial",Font.BOLD,11));
        l.setAlignmentX(Component.LEFT_ALIGNMENT);
        l.setBorder(new EmptyBorder(6,0,3,0));
        return l;
    }
    JLabel leg(String t,Color c){
        JLabel l=new JLabel(t); l.setForeground(c);
        l.setFont(new Font("Arial",Font.PLAIN,12));
        l.setAlignmentX(Component.LEFT_ALIGNMENT);
        return l;
    }
    void styleC(JComboBox<String> cb){
        cb.setBackground(new Color(30,41,59)); cb.setForeground(Color.WHITE);
        cb.setFont(new Font("Monospaced",Font.PLAIN,12));
        cb.setAlignmentX(Component.LEFT_ALIGNMENT);
        cb.setMaximumSize(new Dimension(246,30));
    }
    JButton btn(String t,Color bg){
        JButton b=new JButton(t); b.setBackground(bg); b.setForeground(Color.WHITE);
        b.setFont(new Font("Arial",Font.BOLD,12)); b.setFocusPainted(false);
        b.setBorderPainted(false); b.setAlignmentX(Component.LEFT_ALIGNMENT);
        b.setMaximumSize(new Dimension(246,34));
        b.setCursor(Cursor.getPredefinedCursor(Cursor.HAND_CURSOR));
        return b;
    }
    Component sep(){ return Box.createVerticalStrut(10); }
    Component vgap(int n){ return Box.createVerticalStrut(n); }

    // ===================== PANEL MAPA =====================
    class MapPanel extends JPanel {
        final double LAT_MIN=9.283,LAT_MAX=9.325;
        final double LON_MIN=-75.415,LON_MAX=-75.358;

        MapPanel(){ setBackground(new Color(20,30,48)); }

        Point px(double lat,double lon){
            int x=(int)((lon-LON_MIN)/(LON_MAX-LON_MIN)*getWidth());
            int y=(int)((1-(lat-LAT_MIN)/(LAT_MAX-LAT_MIN))*getHeight());
            return new Point(x,y);
        }

        @Override protected void paintComponent(Graphics g){
            super.paintComponent(g);
            Graphics2D g2=(Graphics2D)g;
            g2.setRenderingHint(RenderingHints.KEY_ANTIALIASING,RenderingHints.VALUE_ANTIALIAS_ON);

            for(Nodo n:nodos.values()){
                Point p=px(n.lat,n.lon); n.px=p.x; n.py=p.y;
            }

            // Aristas normales + etiqueta km (ocultas en modo soloFlujo)
            if(!soloFlujo){
            g2.setStroke(new BasicStroke(1.5f));
            Set<String> dibujadas=new HashSet<>();
            for(Arista a:aristas){
                if(!nodos.containsKey(a.desde)||!nodos.containsKey(a.hasta)) continue;
                String key=a.desde.compareTo(a.hasta)<0?a.desde+"-"+a.hasta:a.hasta+"-"+a.desde;
                if(dibujadas.contains(key)) continue;
                dibujadas.add(key);
                Nodo d=nodos.get(a.desde),h=nodos.get(a.hasta);
                g2.setColor(new Color(255,77,109,150));
                g2.drawLine(d.px,d.py,h.px,h.py);
                // Etiqueta km en el punto medio
                double distKm=haversine(d.lat,d.lon,h.lat,h.lon);
                String kmLabel=String.format("%.2fkm",distKm);
                int mx=(d.px+h.px)/2, my=(d.py+h.py)/2;
                g2.setFont(new Font("Arial",Font.PLAIN,9));
                FontMetrics fm=g2.getFontMetrics();
                int tw=fm.stringWidth(kmLabel);
                g2.setColor(new Color(0,0,0,130));
                g2.fillRoundRect(mx-tw/2-2,my-10,tw+4,13,4,4);
                g2.setColor(new Color(255,200,200));
                g2.drawString(kmLabel,mx-tw/2,my);
            }

            } // fin if(!soloFlujo)

            // Ruta más corta (amarillo) con km
            if(!caminoActual.isEmpty()){
                g2.setStroke(new BasicStroke(4f));
                g2.setColor(new Color(250,204,21));
                for(int i=0;i<caminoActual.size()-1;i++){
                    Nodo a=nodos.get(caminoActual.get(i));
                    Nodo b=nodos.get(caminoActual.get(i+1));
                    if(a==null||b==null) continue;
                    g2.drawLine(a.px,a.py,b.px,b.py);
                    double dk=haversine(a.lat,a.lon,b.lat,b.lon);
                    String lbl=String.format("%.2fkm",dk);
                    int mx=(a.px+b.px)/2, my=(a.py+b.py)/2;
                    g2.setFont(new Font("Arial",Font.BOLD,10));
                    FontMetrics fm2=g2.getFontMetrics();
                    int tw2=fm2.stringWidth(lbl);
                    g2.setColor(new Color(0,0,0,160));
                    g2.fillRoundRect(mx-tw2/2-2,my-11,tw2+4,14,4,4);
                    g2.setColor(new Color(250,204,21));
                    g2.drawString(lbl,mx-tw2/2,my);
                }
            }

            // Flujo maximo (cyan punteado) - aristas dinamicas calculadas por Edmonds-Karp
            if(mostrarFlujo){
                float[] dash={14f,7f};
                g2.setStroke(new BasicStroke(5f,BasicStroke.CAP_ROUND,
                    BasicStroke.JOIN_ROUND,10f,dash,0));
                g2.setColor(new Color(0,188,212));
                for(String[] par : flujoAristasActivas){
                    Nodo a=nodos.get(par[0]), b=nodos.get(par[1]);
                    if(a!=null&&b!=null){
                        g2.setColor(new Color(0,188,212));
                        g2.drawLine(a.px,a.py,b.px,b.py);
                        // Etiqueta de flujo en el punto medio
                        int mx2=(a.px+b.px)/2, my2=(a.py+b.py)/2;
                        String flLabel=par[2];
                        g2.setStroke(new BasicStroke(1f));
                        g2.setFont(new Font("Arial",Font.BOLD,10));
                        FontMetrics fmf=g2.getFontMetrics();
                        int twf=fmf.stringWidth(flLabel);
                        g2.setColor(new Color(0,50,60,200));
                        g2.fillRoundRect(mx2-twf/2-3,my2-11,twf+6,14,4,4);
                        g2.setColor(new Color(0,255,230));
                        g2.drawString(flLabel,mx2-twf/2,my2);
                        // Restaurar trazo punteado para siguiente arista
                        g2.setStroke(new BasicStroke(5f,BasicStroke.CAP_ROUND,
                            BasicStroke.JOIN_ROUND,10f,dash,0));
                    }
                }
                // Etiqueta global de flujo maximo en esquina superior
                g2.setStroke(new BasicStroke(1f));
                String fvLabel = "Flujo max: " + flujoMaximoValor + " u";
                g2.setFont(new Font("Arial",Font.BOLD,13));
                FontMetrics fvFm=g2.getFontMetrics();
                int fvW=fvFm.stringWidth(fvLabel);
                g2.setColor(new Color(0,80,100,220));
                g2.fillRoundRect(getWidth()-fvW-20,8,fvW+16,24,8,8);
                g2.setColor(new Color(0,255,230));
                g2.drawString(fvLabel,getWidth()-fvW-12,25);
            }

            // Nodos
            for(Nodo n:nodos.values()){
                if(soloFlujo && !flujoActual.contains(n.id)) continue;
                boolean enRuta=caminoActual.contains(n.id)||flujoActual.contains(n.id);
                int r=enRuta?14:10;
                // Sombra
                g2.setColor(new Color(0,0,0,80));
                g2.fillOval(n.px-r+2,n.py-r+2,r*2,r*2);
                // Circulo
                g2.setColor(n.getColor());
                g2.fillOval(n.px-r,n.py-r,r*2,r*2);
                g2.setColor(Color.WHITE);
                g2.setStroke(new BasicStroke(2f));
                g2.drawOval(n.px-r,n.py-r,r*2,r*2);
                // Etiqueta
                g2.setFont(new Font("Arial",Font.BOLD,10));
                g2.setColor(Color.WHITE);
                g2.drawString(n.id+" - "+n.nombre,n.px+r+3,n.py+4);
            }

            // Mini leyenda colores en mapa
            g2.setColor(new Color(0,0,0,160));
            g2.fillRoundRect(8,8,260,22,8,8);
            g2.setColor(new Color(250,204,21));
            g2.setFont(new Font("Arial",Font.BOLD,10));
            g2.drawString("━━ Ruta corta",14,23);
            g2.setColor(new Color(0,188,212));
            g2.drawString("╌╌ Flujo max",130,23);
        }
    }

    // ===================== VENTANA AVL CON RECORRIDOS =====================
    static class AVLFrame extends JFrame {
        AVLNode root;
        AVLPanel avlPanel;
        JTextArea txtRecorrido;

        AVLFrame(AVLNode root){
            this.root=root;
            setTitle("Arbol AVL - Nodos Sincelejo");
            setSize(900,600);
            setLocationRelativeTo(null);
            setDefaultCloseOperation(DISPOSE_ON_CLOSE);
            setLayout(new BorderLayout());

            avlPanel=new AVLPanel(root);
            add(avlPanel,BorderLayout.CENTER);

            // Panel inferior con botones de recorrido
            JPanel bottom=new JPanel();
            bottom.setBackground(new Color(15,23,42));
            bottom.setLayout(new BorderLayout());

            JPanel btnPanel=new JPanel();
            btnPanel.setBackground(new Color(15,23,42));

            JButton btnIn =btnAvl("InOrder (Izq-Raiz-Der)",  new Color(59,130,246));
            JButton btnPre=btnAvl("PreOrder (Raiz-Izq-Der)", new Color(16,185,129));
            JButton btnPos=btnAvl("PostOrder (Izq-Der-Raiz)",new Color(245,158,11));

            btnPanel.add(btnIn); btnPanel.add(btnPre); btnPanel.add(btnPos);
            bottom.add(btnPanel,BorderLayout.NORTH);

            txtRecorrido=new JTextArea(3,60);
            txtRecorrido.setEditable(false);
            txtRecorrido.setFont(new Font("Monospaced",Font.PLAIN,12));
            txtRecorrido.setBackground(new Color(30,41,59));
            txtRecorrido.setForeground(Color.WHITE);
            txtRecorrido.setLineWrap(true);
            bottom.add(new JScrollPane(txtRecorrido),BorderLayout.CENTER);
            add(bottom,BorderLayout.SOUTH);

            btnIn.addActionListener(e->{
                List<String> res=new ArrayList<>();
                inOrder(root,res);
                txtRecorrido.setText("InOrder (Izq -> Raiz -> Der):\n"+String.join(" -> ",res));
            });
            btnPre.addActionListener(e->{
                List<String> res=new ArrayList<>();
                preOrder(root,res);
                txtRecorrido.setText("PreOrder (Raiz -> Izq -> Der):\n"+String.join(" -> ",res));
            });
            btnPos.addActionListener(e->{
                List<String> res=new ArrayList<>();
                postOrder(root,res);
                txtRecorrido.setText("PostOrder (Izq -> Der -> Raiz):\n"+String.join(" -> ",res));
            });
        }

        static JButton btnAvl(String t,Color c){
            JButton b=new JButton(t);
            b.setBackground(c); b.setForeground(Color.WHITE);
            b.setFont(new Font("Arial",Font.BOLD,11));
            b.setFocusPainted(false); b.setBorderPainted(false);
            return b;
        }

        static void inOrder(AVLNode n,List<String> res){
            if(n==null) return;
            inOrder(n.left,res); res.add(n.key+"("+n.value+")"); inOrder(n.right,res);
        }
        static void preOrder(AVLNode n,List<String> res){
            if(n==null) return;
            res.add(n.key+"("+n.value+")"); preOrder(n.left,res); preOrder(n.right,res);
        }
        static void postOrder(AVLNode n,List<String> res){
            if(n==null) return;
            postOrder(n.left,res); postOrder(n.right,res); res.add(n.key+"("+n.value+")");
        }
    }

    static class AVLPanel extends JPanel {
        AVLNode root;
        AVLPanel(AVLNode root){ this.root=root; setBackground(new Color(15,23,42)); }

        @Override protected void paintComponent(Graphics g){
            super.paintComponent(g);
            Graphics2D g2=(Graphics2D)g;
            g2.setRenderingHint(RenderingHints.KEY_ANTIALIASING,RenderingHints.VALUE_ANTIALIAS_ON);
            if(root!=null) draw(g2,root,getWidth()/2,45,getWidth()/4,0);
        }

        void draw(Graphics2D g2,AVLNode n,int x,int y,int off,int depth){
            if(n.left!=null){
                g2.setColor(new Color(96,165,250));
                g2.setStroke(new BasicStroke(1.5f));
                g2.drawLine(x,y,x-off,y+72);
                draw(g2,n.left,x-off,y+72,Math.max(off/2,20),depth+1);
            }
            if(n.right!=null){
                g2.setColor(new Color(96,165,250));
                g2.setStroke(new BasicStroke(1.5f));
                g2.drawLine(x,y,x+off,y+72);
                draw(g2,n.right,x+off,y+72,Math.max(off/2,20),depth+1);
            }
            g2.setColor(new Color(59,130,246));
            g2.fillOval(x-30,y-20,60,40);
            g2.setColor(new Color(147,197,253));
            g2.setStroke(new BasicStroke(1.5f));
            g2.drawOval(x-30,y-20,60,40);
            g2.setColor(Color.WHITE);
            g2.setFont(new Font("Arial",Font.BOLD,11));
            FontMetrics fm=g2.getFontMetrics();
            g2.drawString(n.key,x-fm.stringWidth(n.key)/2,y-3);
            g2.setFont(new Font("Arial",Font.PLAIN,9));
            String nm=n.value.length()>10?n.value.substring(0,9)+"...":n.value;
            g2.drawString(nm,x-fm.stringWidth(nm)/2,y+11);
        }
    }

    public static void main(String[] args){
        SwingUtilities.invokeLater(GrafoSincelejoV::new);
    }
}
